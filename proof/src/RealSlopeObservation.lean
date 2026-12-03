import RealCalibration

/-! Each product of coefficient laws with power bounds on intervals gives
the predicted entropy at almost every coefficient. The coefficient laws
can be chosen separately for each stationary component. -/
namespace BanajiYu.Signed.RealClock
open Finset Filter MeasureTheory ProbabilityTheory Prefix Stationary Components
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0 < τ)
  (p : Weights C) (P : Measure (Paths C)) [IsProbabilityMeasure P]

theorem original_slope_observation
    (erg : ∀ m : ℕ,m ≠ 0 → Ergodic ((step C τ hτ.le)^[m]) P) (typ : ∀ᵐ w ∂P,Typical C p w)
    (ν : Fin (k+1) → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] {s : ℝ} (hs : 0 < s)
    (K : ℝ≥0) (mass : ∀ i y a,0 < a → ν i (Metric.ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) :
    ∀ᵐ e ∂Measure.pi ν,∃ R₀ > (0:ℝ),∀ rad ≥ R₀,Tendsto
      (fun j : ℕ => (observation P (projectedLaw C τ hτ e) rad j/j)/Real.log 2) atTop (𝓝 (min 1 (originalRate C p))) := by
  let T := step C τ hτ.le
  let r := shape C τ
  let d := vectorDigit C τ
  let b := Real.exp (-τ)
  have et : Ergodic T P := by simpa only [Function.iterate_one] using erg 1 one_ne_zero
  obtain ⟨D,_,sep⟩ := phase_gap T r d P et.measurable (measurable_shape C τ)
    (measurable_vectorDigit C τ) hτ hs ν K mass
    (Eventually.of_forall fun w => Eventually.of_forall fun m u v ne => original_real_vector_gap C τ hτ.le w u v ne)
  have eqn := stationary_reward C τ hτ P et _ _ (meanRoof_pos C p) (typ.mono fun _ hw => hw.1) (typ.mono fun _ hw => hw.2)
  change (∫ w,nats (shapeLaw C τ (r w)) ∂P)/τ = originalRate C p at eqn
  filter_upwards [sep] with e hx
  let g := fun (w : Paths C) v (z : Picks C τ v) => ∑ i,d w v z i*e i
  let M := digitBound C τ*(∑ i,|e i|)
  have hM : 0 ≤ M := mul_nonneg (digitBound_nonneg ..) (sum_nonneg fun _ _ => abs_nonneg _)
  have bound (w : Paths C) (z : Picks C τ (r w)) : |g w (r w) z| ≤ M := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show M = digitBound C τ*∑ i,|e i| from rfl,mul_sum]
    exact sum_le_sum fun i _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_right (vectorDigit_bound C τ w _ z i) (abs_nonneg _))
  have mg (v) (z : Picks C τ v) : Measurable (fun w => g w v z) :=
    univ.measurable_fun_sum fun i _ => (measurable_vectorDigit C τ v z i).mul_const _
  refine ⟨max 1 (M/(1-b)),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro rad hrad
  have hr := (le_max_right (1:ℝ) (M/(1-b))).trans hrad
  have diam : 1 ≤ 2*rad := by linarith [(le_max_left (1:ℝ) (M/(1-b))).trans hrad]
  have form := continuous_phase_rate T erg r (measurable_shape C τ) (shapeLaw C τ) g mg hτ hM hr diam bound hx
  have reg := phase_block_regular T et.measurable r (measurable_shape C τ) (shapeLaw C τ) g mg b
  have hb : 0 < b := Real.exp_pos _
  have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  let q := fun w => shapeLaw C τ (r w)
  have win := block_windows T (projected r d e) q erg hb hlt hM hr bound reg
  have lim := mean_limit (projectedLaw C τ hτ e) reg.kernel (fun w => rule_prob b (projected r d e) q (orbit T w))
    (fun w => rule_bounded hb hlt hM hr (projected r d e) q bound (orbit T w)) win
  change upperRate P (projectedLaw C τ hτ e) rad / Real.log 2 = _ at form
  rw [← eqn,← form]
  exact lim.div_const (Real.log 2)

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_slope_observation

