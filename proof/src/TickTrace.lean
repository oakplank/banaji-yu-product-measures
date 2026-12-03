import TickPath
import TickMatrix

/-! Expose the full sequence of visited states in a finite block. At a fixed
entrance state, its original Markov path and the unused iid future factor
exactly. The statement also holds from an arbitrary entrance distribution. -/
namespace BanajiYu.Signed.Trace
open Finset MeasureTheory ProbabilityTheory Tick
open scoped ENNReal BigOperators
noncomputable section
variable {S W Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSpace W] [MeasurableSpace Y]

theorem lift_product (lambda : Measure S) [IsFiniteMeasure lambda] (P : Measure W) [IsProbabilityMeasure P]
    (f : S × W → Y × W) (mf : Measurable f) (K : S → Measure Y)
    (row : ∀ s,P.map (fun w => f (s,w)) = (K s).prod P) :
    (lambda.prod P).map f = (lambda.bind K).prod P := by
  apply Measure.ext_prod
  intro E F hE hF
  rw [Measure.map_apply mf (hE.prod hF),Measure.prod_apply (mf (hE.prod hF)),Measure.prod_prod]
  have one (s : S) : P ((fun w => f (s,w)) ⁻¹' (E ×ˢ F)) = K s E * P F := by
    have m : Measurable (fun w => f (s,w)) := mf.comp (measurable_const.prodMk measurable_id)
    rw [← Measure.map_apply m (hE.prod hF),row,Measure.prod_prod]
  change (∫⁻ s, P ((fun w => f (s,w)) ⁻¹' (E ×ˢ F)) ∂lambda) = _
  simp_rw [one]
  rw [lintegral_mul_const _ (measurable_of_countable _),← Measure.bind_apply hE (measurable_of_countable _).aemeasurable]

abbrev History (S : Type*) (n : ℕ) := (Fin n → S) × S

def extend (s : S) {n : ℕ} (y : History S n) : History S (n+1) := (Fin.cons s y.1,y.2)

def visit (move : S × W → S × W) : (n : ℕ) → S × W → History S n × W
  | 0,z => (((fun i => i.elim0),z.1),z.2)
  | n+1,z => let p := visit move n (move z); (extend z.1 p.1,p.2)

theorem measurable_visit (move : S × W → S × W) (m : Measurable move) (n : ℕ) : Measurable (visit move n) := by
  induction n with
  | zero => exact (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  | succ n ih =>
    have b := ih.comp m
    let e := fun z : S × History S n => extend z.1 z.2
    exact (((measurable_of_countable e).comp (measurable_fst.prodMk (measurable_fst.comp b))).prodMk (measurable_snd.comp b))

def historyLaw (K : S → Measure S) : (n : ℕ) → S → Measure (History S n)
  | 0,s => Measure.dirac ((fun i => i.elim0),s)
  | n+1,s => ((K s).bind (historyLaw K n)).map (extend s)

theorem history_probability (K : S → Measure S) (hp : ∀ s,IsProbabilityMeasure (K s)) (n : ℕ) (s : S) :
    IsProbabilityMeasure (historyLaw K n s) := by
  induction n generalizing s with
  | zero => dsimp [historyLaw]; infer_instance
  | succ n ih =>
    let inst := hp s
    have bindp : IsProbabilityMeasure ((K s).bind (historyLaw K n)) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
      simp [measure_univ (μ := historyLaw K n _) ]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr bindp

theorem original_trace (P : Measure W) [IsProbabilityMeasure P] (move : S × W → S × W) (mm : Measurable move)
    (K : S → Measure S) (hp : ∀ s,IsProbabilityMeasure (K s))
    (one : ∀ s,P.map (fun w => move (s,w)) = (K s).prod P) (n : ℕ) (s : S) :
    P.map (fun w => visit move n (s,w)) = (historyLaw K n s).prod P := by
  induction n generalizing s with
  | zero => exact (Measure.dirac_prod (ν := P) ((fun i : Fin 0 => i.elim0),s)).symm
  | succ n ih =>
    let add := Prod.map (extend (n := n) s) (id : W → W)
    have ma : Measurable add := (measurable_of_countable _).prodMap measurable_id
    have ms : Measurable (fun w => move (s,w)) := mm.comp (measurable_const.prodMk measurable_id)
    have mv := measurable_visit move mm n
    let inst := hp s
    have bindp : IsProbabilityMeasure ((K s).bind (historyLaw K n)) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
      have h (u : S) : historyLaw K n u Set.univ = 1 := (history_probability K hp n u).measure_univ
      simp_rw [h]
      simp
    calc
      P.map (fun w => visit move (n+1) (s,w)) = ((P.map (fun w => move (s,w))).map (visit move n)).map add := by
        rw [Measure.map_map ma mv,Measure.map_map (ma.comp mv) ms]; rfl
      _ = _ := by
        rw [one,lift_product (K s) P (visit move n) mv (historyLaw K n) ih]
        rw [show add = Prod.map (extend s) id from rfl,← Measure.map_prod_map _ P (measurable_of_countable _) measurable_id,
          Measure.map_id]
        rfl

theorem signed_clock_trace {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (n : ℕ) (x : State R) :
    (future Q).map (fun w => visit (advance L flip) n (x,w)) = (historyLaw (step Q L flip) n x).prod (future Q) :=
  original_trace (future Q) _ (measurable_advance L flip) _ (step_prob Q L flip) (conditional_step Q L flip) n x

end
end BanajiYu.Signed.Trace

#print axioms BanajiYu.Signed.Trace.lift_product
#print axioms BanajiYu.Signed.Trace.measurable_visit
#print axioms BanajiYu.Signed.Trace.history_probability
#print axioms BanajiYu.Signed.Trace.original_trace
#print axioms BanajiYu.Signed.Trace.signed_clock_trace

