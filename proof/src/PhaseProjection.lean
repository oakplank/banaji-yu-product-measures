import PhaseKernel
import PhysicalGap

/-! Project a vector of physical digits with an independent vector of
reciprocal inputs. The phase measure may have arbitrary dependencies.
Finitely many rule shapes suffice even when the translations vary continuously. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components Signed
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
variable {Ω R : Type*} [MeasurableSpace Ω] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,Nonempty (A u)] {k : ℕ}
  (T : Ω → Ω) (r : Ω → R) (d : Ω → (v : R) → A v → Fin (k+1) → ℝ)

abbrev physicalWord (w : Ω) (m : ℕ) := (t : Fin m) → A (r (T^[t.val] w))
def coordinatePrefix (b : ℝ) (w : Ω) (m : ℕ) (z : physicalWord (A := A) T r w m) (i : Fin (k+1)) :=
  ∑ t : Fin m,b^t.val*d (T^[t.val] w) (r (T^[t.val] w)) (z t) i
def projected (e : Fin (k+1) → ℝ) (w : Ω) (z : A (r w)) := ∑ i,d w (r w) z i*e i

omit [MeasurableSpace Ω] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] [∀ u,Nonempty (A u)] [∀ u,Fintype (A u)] in
theorem projected_value (b : ℝ) (e : Fin (k+1) → ℝ) (w : Ω) (m : ℕ) (z : physicalWord (A := A) T r w m) :
    prefixValue b (fun t => projected r d e (T^[t] w)) m z = ∑ i,coordinatePrefix T r d b w m z i*e i := by
  unfold prefixValue projected coordinatePrefix
  simp only [mul_sum,sum_mul,← mul_assoc]
  rw [sum_comm]

theorem phase_gap (P : Measure Ω) [IsProbabilityMeasure P] (mt : Measurable T) (mr : Measurable r)
    (md : ∀ v z i,Measurable fun w => d w v z i) {τ S ζ : ℝ} (hS : 0<S) (hs : 0<ζ)
    (μ : Fin (k+1) → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] (K : ℝ≥0)
    (mass : ∀ i y s,0<s → μ i (Metric.ball y s) ≤ ENNReal.ofReal ((K:ℝ)*s^ζ))
    (gap : ∀ᵐ w ∂P,∀ᶠ m : ℕ in atTop,∀ u v : physicalWord (A := A) T r w m,u ≠ v → ∃ i,
      Real.exp (-S*m) ≤ |coordinatePrefix T r d (Real.exp (-τ)) w m u i-coordinatePrefix T r d (Real.exp (-τ)) w m v i|) :
    ∃ D > (0:ℝ),∀ᵐ e ∂Measure.pi μ,∀ᵐ w ∂P,ExponentialGap τ D (fun t => projected r d e (T^[t] w)) := by
  classical
  let b := Real.exp (-τ)
  let U := Seed A × Seed A
  let C := Fintype.card U
  let count := fun m : ℕ => Fintype.card (Fin m → U)
  have count_le (m : ℕ) : count m ≤ C^m := by simp only [count,C,Fintype.card_fun,Fintype.card_fin,le_refl]
  let read := fun (z : Seed A) (w : Ω) (i : Fin (k+1)) => d w (r w) (z (r w)) i
  have mread (z : Seed A) (i : Fin (k+1)) : Measurable (fun w => read z w i) :=
    finite_select r mr (fun v w => d w v (z v) i) (fun v => md v (z v) i)
  let value := fun {m : ℕ} (z : Fin m → U) (w : Ω) i => ∑ t : Fin m,
    b^t.val*(read (z t).1 (T^[t.val] w) i-read (z t).2 (T^[t.val] w) i)
  let coef := fun m (l : Fin (count m)) => value ((Fintype.equivFin (Fin m → U)).symm l)
  have mc (m) (l : Fin (count m)) (i) : Measurable (fun w => coef m l w i) := by
    apply univ.measurable_fun_sum
    intro t _
    exact measurable_const.mul (((mread _ i).comp (mt.iterate t.val)).sub ((mread _ i).comp (mt.iterate t.val)))
  obtain ⟨D,hD,rate⟩ := exists_rate hS hs C
  have proj := BanajiYu.ae_exponential_projected_separation P μ count C count_le coef mc (Real.exp (-S)) (Real.exp (-D)) ζ
    (Real.exp_pos _) (Real.exp_pos _) K rate mass
  refine ⟨D,hD,?_⟩
  filter_upwards [proj] with e he
  filter_upwards [he,gap] with w hw hg
  filter_upwards [hw,hg] with m hp hm
  intro u v ne
  obtain ⟨i,hi⟩ := hm u v ne
  let seed := fun (a : R) (z : A a) => Function.update (fun q => Classical.arbitrary (A q)) a z
  let z := fun t : Fin m => (seed (r (T^[t.val] w)) (u t),seed (r (T^[t.val] w)) (v t))
  have val (j) : value z w j = coordinatePrefix T r d b w m u j-coordinatePrefix T r d b w m v j := by
    simp only [value,read,z,seed,Function.update_self,coordinatePrefix,mul_sub,sum_sub_distrib]
  have pow' (x : ℝ) : Real.exp (-x)^m = Real.exp (-x*(m:ℝ)) := by rw [← Real.exp_nat_mul,mul_comm]
  have sp := hp (Fintype.equivFin (Fin m → U) z)
  simp only [coef,Equiv.symm_apply_apply,pow',val] at sp
  have bound := sp ⟨i,hi⟩
  rw [projected_value,projected_value,← sum_sub_distrib]
  simpa only [sub_mul] using bound

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.projected_value
#print axioms BanajiYu.Stationary.phase_gap
