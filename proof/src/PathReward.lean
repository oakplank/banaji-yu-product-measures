import BufferedMacro
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A one-step reward with a finite-state correction telescopes on actual
finite paths. The next state and the observed path may be dependent. -/
namespace BanajiYu.Signed.Trace
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

variable {S T : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]

theorem bind_real (μ : Measure S) [IsProbabilityMeasure μ] (D : S → Measure T) [∀ s,IsProbabilityMeasure (D s)]
    (E : Set T) (mE : MeasurableSet E) : (μ.bind D).real E = ∑ s,μ.real {s}*(D s).real E := by
  unfold Measure.real
  rw [Measure.bind_apply mE (measurable_of_finite D).aemeasurable,lintegral_fintype,
    ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top (measure_ne_top (D s) _) (measure_ne_top μ _))]
  exact sum_congr rfl fun _ _ => by rw [ENNReal.toReal_mul,mul_comm]

theorem finite_mean (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) : (∫ x,f x ∂μ) = ∑ x,μ.real {x}*f x :=
  integral_fintype Integrable.of_finite

theorem finite_bind_mean [Fintype T] [MeasurableSingletonClass T]
    (μ : Measure S) [IsProbabilityMeasure μ] (D : S → Measure T) [∀ s,IsProbabilityMeasure (D s)] (f : T → ℝ) :
    (∫ t,f t ∂(μ.bind D)) = ∫ s,(∫ t,f t ∂D s) ∂μ := by
  let inst := Mark.bind_probability μ D
  rw [finite_mean,finite_mean]
  simp_rw [bind_real μ D _ (measurableSet_singleton _),finite_mean (D _) f,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

def totalReward (f : S → ℝ) {n : ℕ} (v : History S n) := ∑ j, f (v.1 j)

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma extends_reward (f : S → ℝ) {n : ℕ} (v : History S n) (s : S) :
    totalReward f (extend s v) = f s+totalReward f v := by
  simp [totalReward,extend,Fin.sum_univ_succ]

theorem history_reward (K : S → Measure S) [∀ s,IsProbabilityMeasure (K s)] (f u : S → ℝ) (c : ℝ)
    (drift : ∀ s,f s+(∫ t,u t ∂K s) = c+u s) (n : ℕ) (s : S) :
    (∫ h,totalReward f h+u h.2 ∂historyLaw K n s) = (n:ℝ)*c+u s := by
  induction n generalizing s with
  | zero => simp [historyLaw,totalReward]
  | succ n ih =>
    let H := historyLaw K n
    let inst (v : S) : IsProbabilityMeasure (H v) := history_probability K (fun _ => inferInstance) n v
    let fn := fun v : History S n => totalReward f v+u v.2
    let g := fun v : History S (n+1) => totalReward f v+u v.2
    have add (v : History S n) : g (extend s v) = f s+fn v := by
      change totalReward f (extend s v)+u v.2 = _
      rw [extends_reward]
      exact add_assoc _ _ _
    have inner (v : S) : (∫ h,f s+fn h ∂H v) = (f s+(n:ℝ)*c)+u v := by
      rw [integral_add (integrable_const _) (Integrable.of_finite),integral_const]
      change _ + (∫ h,totalReward f h+u h.2 ∂historyLaw K n v) = _
      rw [ih]
      simp [add_assoc]
    change (∫ h,g h ∂((K s).bind H).map (extend s)) = _
    rw [integral_map (measurable_of_finite (extend s)).aemeasurable (measurable_of_finite g).aestronglyMeasurable]
    change (∫ h,g (extend s h) ∂(K s).bind H) = _
    simp_rw [add]
    rw [finite_bind_mean (K s) H]
    simp_rw [inner]
    rw [integral_add (integrable_const _) Integrable.of_finite,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,Nat.cast_succ]
    linarith [drift s]

end
end BanajiYu.Signed.Trace

#print axioms BanajiYu.Signed.Trace.bind_real
#print axioms BanajiYu.Signed.Trace.finite_bind_mean
#print axioms BanajiYu.Signed.Trace.history_reward
