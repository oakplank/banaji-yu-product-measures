import RealAdvance
import PhysicalRenewal

/-! The physical time map is measurable on the original rule stream, real
residual age, and sign. Its stopping count uses the true renewal inequality. -/
namespace BanajiYu.Signed.RealClock
open MeasureTheory Finset Set
noncomputable section
variable {ι : Type*} {S : System ι} {n : ℕ}

def recorded (P : State S n) := (P.rule,P.age,P.reflected)
instance stateMeasurableSpace : MeasurableSpace (State S n) := MeasurableSpace.comap recorded inferInstance
theorem measurable_recorded : Measurable (recorded (S := S) (n := n)) := comap_measurable _
theorem measurable_rule (j : ℕ) : Measurable fun P : State S n => P.rule j :=
  (measurable_pi_apply j).comp measurable_recorded.fst
theorem measurable_age : Measurable fun P : State S n => P.age := measurable_recorded.snd.fst
theorem measurable_reflected : Measurable fun P : State S n => P.reflected := measurable_recorded.snd.snd
theorem measurable_sign : Measurable fun P : State S n => sign P :=
  (measurable_of_finite (fun b : Bool => if b then (-1:ℝ) else 1)).comp measurable_reflected

variable [Fintype ι]

theorem measurable_elapsed (j : ℕ) : Measurable fun P : State S n => elapsed P j :=
  (range j).measurable_fun_sum fun i _ => (measurable_of_finite (roof S)).comp (measurable_rule i)

theorem measurable_weight (j : ℕ) : Measurable fun P : State S n => weight P j :=
  (range j).measurable_fun_prod fun i _ => (measurable_of_finite (slope S)).comp (measurable_rule i)

theorem measurable_cut (t : ℝ) : Measurable fun P : State S n => cut P t :=
  measurable_find (fun P : State S n => cut_exists P (P.age+t))
    (fun j => measurableSet_lt (measurable_age.add_const t) (measurable_elapsed (j+1)))

theorem measurable_at_nat {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (s : X → ℕ)
    (ms : Measurable s) (f : ℕ → X → Y) (mf : ∀ j,Measurable (f j)) : Measurable fun x => f (s x) x :=
  (measurable_from_prod_countable_left (f := fun z : X × ℕ => f z.2 z.1) mf).comp (measurable_id.prodMk ms)

theorem measurable_advance (t : ℝ) (ht : 0≤t) : Measurable (fun P : State S n => advance P t ht) := by
  apply measurable_comap_iff.mpr
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    exact measurable_at_nat _ (measurable_cut t) (fun a P => P.rule (a+j)) (fun a => measurable_rule (a+j))
  · apply Measurable.prodMk
    · exact (measurable_age.add_const t).sub (measurable_at_nat _ (measurable_cut t) _ measurable_elapsed)
    · have mw := measurable_at_nat (fun P : State S n => cut P t) (measurable_cut t) (fun j P => weight P j) measurable_weight
      exact ((measurable_of_finite (fun b : Bool => !b)).comp measurable_reflected).ite
        (measurableSet_lt mw measurable_const) measurable_reflected

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.measurable_cut
#print axioms BanajiYu.Signed.RealClock.measurable_advance
