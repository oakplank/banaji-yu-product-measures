import TickTrace

/-! Identify the endpoint matrix with the law of the full genuine finite
history. For independent clocks the sampled powers are the products of the
coordinate endpoint probabilities. -/
namespace BanajiYu.Signed.Trace
open Finset MeasureTheory ProbabilityTheory Markov
open scoped ENNReal BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

theorem history_endpoint (K : S → Measure S) (hp : ∀ s,IsProbabilityMeasure (K s)) (n : ℕ) (s t : S) :
    (historyLaw K n s).real (Prod.snd ⁻¹' {t}) = iterate (fun x y => (K x).real {y}) n s t := by
  classical
  let A := fun x y => (K x).real {y}
  induction n generalizing s with
  | zero =>
    by_cases h : s=t <;> simp [historyLaw,iterate,Measure.real,Set.indicator,h]
  | succ n ih =>
    let E : Set (History S n) := Prod.snd ⁻¹' {t}
    have mE : MeasurableSet E := (measurableSet_singleton t).preimage measurable_snd
    let J : Set (History S (n+1)) := Prod.snd ⁻¹' {t}
    have mJ : MeasurableSet J := (measurableSet_singleton t).preimage measurable_snd
    have pre : extend s ⁻¹' J = E := rfl
    have law : historyLaw K (n+1) s J = ∑ v,historyLaw K n v E*K s {v} := by
      rw [historyLaw,Measure.map_apply (measurable_of_finite (extend s)) mJ,pre,
        Measure.bind_apply mE (measurable_of_finite _).aemeasurable,lintegral_fintype]
    have finite (v : S) : historyLaw K n v E*K s {v} ≠ ∞ := by
      let inst := hp s
      let hist := history_probability K hp n v
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have equal := congrArg ENNReal.toReal law
    rw [ENNReal.toReal_sum (fun v _ => finite v)] at equal
    calc
      _ = ∑ v,(historyLaw K n v E*K s {v}).toReal := equal
      _ = ∑ v,iterate A 1 s v*iterate A n v t := by
        apply sum_congr rfl
        intro v _
        have e : iterate A 1 s v = A s v := by simp [iterate]
        rw [e,ENNReal.toReal_mul,mul_comm]
        exact congrArg (fun z => A s v*z) (ih v)
      _ = _ := by simpa only [Nat.add_comm 1 n] using (iterate_add A 1 n s t).symm

end
end BanajiYu.Signed.Trace

#print axioms BanajiYu.Signed.Trace.history_endpoint
