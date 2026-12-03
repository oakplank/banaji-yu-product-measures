import StationaryMean
import OriginalStopEntropy

/-! The difference between a long observed entropy increment and the
entropy of its shifted tail has zero mean per level. A nonnegative difference
therefore tends to zero in probability. Its shift can vary with the scale. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem small_events (f : ℕ → Ω → ℝ) :
    TendstoInMeasure P f atTop (fun _ => 0) ↔
    ∀ t > 0,∀ ρ > 0,∀ᶠ n : ℕ in atTop,P.real {w | t ≤ |f n w|} < ρ := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [sub_zero,Real.norm_eq_abs]
  constructor
  · exact fun h t ht ρ hρ => (h t ht).eventually_lt_const hρ
  · intro h t ht
    apply Metric.tendsto_nhds.mpr
    intro ρ hρ
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg] using h t ht ρ hρ

def increment (T : Ω → Ω) (ν : Ω → Measure ℝ) (rad C : ℝ) (K : ℕ → ℕ) (q n : ℕ) (w : Ω) :=
  (meshH (ν w) rad (n+q*n)-meshH (ν w) rad n-meshH (ν (T^[K n] w)) rad (q*n)+C)/((q*n:ℕ):ℝ)

theorem increment_small (T : Ω → Ω) (stat : MeasurePreserving T P P) (ν : Ω → Measure ℝ)
    (mn : MeasurableLaw ν) (prob : ∀ w,IsProbabilityMeasure (ν w)) {rad : ℝ} (env : ∀ w,∀ᵐ x ∂(ν w),|x| ≤ rad)
    (low : LowerWindows P ν rad) (C : ℝ) (K : ℕ → ℕ) (q : ℕ) (hq : 0<q)
    (nn : ∀ n w,0 ≤ increment T ν rad C K q n w) : TendstoInMeasure P (increment T ν rad C K q) atTop (fun _ => 0) := by
  let H := fun n w => meshH (ν w) rad n
  have ih (n : ℕ) : Integrable (H n) P := mesh_int ν mn prob rad n
  have it (n : ℕ) : Integrable (fun w => H (q*n) (T^[K n] w)) P :=
    (stat.iterate (K n)).integrable_comp_of_integrable (ih _)
  have ib (n : ℕ) : Integrable (increment T ν rad C K q n) P :=
    ((((ih _).sub (ih _)).sub (it n)).add (integrable_const C)).div_const _
  apply in_measure_of_mean_bound P _ _ 0 ib nn (Eventually.of_forall fun n w => by rw [sub_zero,abs_of_nonneg (nn n w)])
  have lim := mean_increment_budget (observation P ν rad) (upperRate P ν rad) C q hq (mean_limit ν mn prob env low)
  apply lim.congr
  intro n
  have mp := stat.iterate (K n)
  have iteq : (∫ w,H (q*n) (T^[K n] w) ∂P) = ∫ w,H (q*n) w ∂P := by
    have h := integral_map (μ := P) mp.measurable.aemeasurable
      (show AEStronglyMeasurable (H (q*n)) (P.map (T^[K n])) by rw [mp.map_eq]; exact (ih _).aestronglyMeasurable)
    rw [mp.map_eq] at h
    exact h.symm
  change _ = ∫ w, (H (n+q*n) w-H n w-H (q*n) (T^[K n] w)+C)/((q*n:ℕ):ℝ) ∂P
  have idiff : Integrable (fun w => H (n+q*n) w-H n w) P := (ih (n+q*n)).sub (ih n)
  have idiff' : Integrable (fun w => H (n+q*n) w-H n w-H (q*n) (T^[K n] w)) P := idiff.sub (it n)
  rw [integral_div,integral_add idiff' (integrable_const C),
    integral_sub idiff (it n),integral_sub (ih (n+q*n)) (ih n),iteq]
  simp [observation,H]

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.small_events
#print axioms BanajiYu.Stationary.increment_small
