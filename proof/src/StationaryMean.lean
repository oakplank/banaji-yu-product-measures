import StationaryHigh

/-! The upper entropy rate of the actual phase-indexed family is a limit
in mean for the observations of its individual scalar laws. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
theorem zero_deviation (ν : Measure ℝ) [IsProbabilityMeasure ν] {rad L : ℝ}
    (env : ∀ᵐ x ∂ν,|x| ≤ rad) (m : ℕ) : L-meshH ν rad m ≤ loss ν rad L 0 m := by
  let P := table ν (mesh 0) (mesh (0+m)) (cells rad 0) (cells rad (0+m))
  have chain : (∑ i, row P i * entropy P i) = meshH ν rad m - meshH ν rad 0 := by
    simpa only [Nat.zero_add,P] using mesh_chain ν rad env 0 m
  have total : (∑ i, row P i) = 1 := rows_total ν rad env 0 m
  calc
    _ ≤ L - (meshH ν rad m - meshH ν rad 0) := by linarith [(mesh_envelope ν rad 0).1]
    _ = ∑ i, row P i * (L - entropy P i) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul,total,one_mul,chain]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right ..)
      (sum_nonneg fun _ _ => measureReal_nonneg)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Ω → Measure ℝ) (mn : MeasurableLaw ν) (prob : ∀ w,IsProbabilityMeasure (ν w))
    {rad : ℝ} (env : ∀ w,∀ᵐ x ∂(ν w),|x| ≤ rad) (low : LowerWindows P ν rad)
include mn prob env low

theorem mean_abs : let α := upperRate P ν rad
    Tendsto (fun m : ℕ => (∫ w,|meshH (ν w) rad m-α*m| ∂P)/m) atTop (𝓝 0) := by
  let α := upperRate P ν rad
  let H := fun m ω => meshH (ν ω) rad m
  change Tendsto (fun m : ℕ => (∫ ω, |H m ω-α*m| ∂P)/m) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro t ht
  let δ := t/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let r := max 0 (α-δ)
  obtain ⟨m₀,hd₀⟩ := near_loss ν prob env low hδ
  have upper := (obs_bounds (P := P) ν mn prob rad).2.2.2 (α+δ) (lt_add_of_pos_right _ hδ)
  filter_upwards [upper,eventually_ge_atTop m₀,eventually_gt_atTop (0:ℕ)] with m hm hmin hmpos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  let D := fun w => loss (ν w) rad (r*m) 0 m
  have hL : 0 ≤ r*m := mul_nonneg (le_max_left ..) hm'.le
  have hi : Integrable (H m) P := mesh_int ν mn prob rad m
  have di : Integrable D P := integrable_of_range (loss_meas ν mn ..) (fun w => @loss_bounds (ν w) (prob w) _ _ (env w) hL 0 m)
  have down (ω) : α*m-H m ω ≤ δ*m+D ω := by
    have h := @zero_deviation (ν ω) (prob ω) _ (r*m) (env ω) m
    have a := mul_le_mul_of_nonneg_right (show α-δ ≤ r from le_max_right ..) hm'.le
    change r*m-H m ω ≤ D ω at h
    linarith
  have bound (ω) : |H m ω-α*m| ≤ H m ω-α*m + 2*(δ*m+D ω) := by
    have d0 := (@loss_bounds (ν ω) (prob ω) _ _ (env ω) hL 0 m).1
    change 0 ≤ D ω at d0
    exact abs_le.mpr ⟨by linarith [down ω],by linarith [mul_nonneg hδ.le hm'.le]⟩
  have lhs := (hi.sub (integrable_const (α*m))).abs
  have rhs := (hi.sub (integrable_const (α*m))).add (((integrable_const (δ*m)).add di).const_mul 2)
  have h := integral_mono lhs rhs bound
  change (∫ ω, |H m ω-α*m| ∂P) ≤ ∫ ω, (H m ω-α*m)+2*(δ*m+D ω) ∂P at h
  have ia : Integrable (fun ω => H m ω-α*m) P := hi.sub (integrable_const _)
  have ib : Integrable (fun ω => 2*(δ*m+D ω)) P := ((integrable_const _).add di).const_mul 2
  rw [integral_add ia ib,integral_sub hi (integrable_const (α*m)),integral_const_mul (2:ℝ) (fun ω => δ*m+D ω),
    integral_add (integrable_const (δ*m)) di] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have loss : (∫ ω, D ω ∂P) ≤ δ*m := hd₀ m hmin 0
  have hobs : (∫ ω, H m ω ∂P) < (α+δ)*m := (div_lt_iff₀ hm').mp hm
  have nn : 0 ≤ (∫ ω, |H m ω-α*m| ∂P)/(m:ℝ) := div_nonneg (integral_nonneg fun _ => abs_nonneg _) hm'.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  apply (div_lt_iff₀ hm').mpr
  dsimp [δ] at *
  nlinarith [mul_pos ht hm']

theorem mean_limit : Tendsto (fun m : ℕ => observation P ν rad m / m) atTop (𝓝 (upperRate P ν rad)) := by
  let α := upperRate P ν rad
  let H := fun m ω => meshH (ν ω) rad m
  have lim := mean_abs ν mn prob env low
  apply Metric.tendsto_nhds.mpr
  intro t ht
  filter_upwards [lim.eventually_lt_const ht,eventually_gt_atTop (0:ℕ)] with m hm hmpos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hi : Integrable (H m) P := mesh_int ν mn prob rad m
  have h : |∫ ω, H m ω-α*m ∂P| ≤ ∫ ω, |H m ω-α*m| ∂P := abs_integral_le_integral_abs
  rw [integral_sub hi (integrable_const (α*m))] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [Real.dist_eq]
  change |(∫ ω, H m ω ∂P)/m-α| < t
  rw [show (∫ ω, H m ω ∂P)/m-α = ((∫ ω, H m ω ∂P)-α*m)/m by field_simp,abs_div,abs_of_pos hm']
  exact (div_le_div_of_nonneg_right h hm'.le).trans_lt hm

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.mean_abs
#print axioms BanajiYu.Stationary.mean_limit
