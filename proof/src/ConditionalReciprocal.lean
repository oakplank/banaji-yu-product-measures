import PhysicalMarginal

/-! A conditional input with a bounded support and interval power gives
the same exponent to its actual signed, rescaled reciprocal. -/
namespace BanajiYu.Signed.Coding
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
noncomputable section

theorem point_null (μ : Measure ℝ) {s : ℝ} (hs : 0 < s) (K : ℝ≥0)
    (mass : ∀ y a,0 < a → μ (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) (x : ℝ) : μ {x}=0 := by
  have cont : Continuous (fun a : ℝ => ENNReal.ofReal ((K:ℝ)*a^s)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
  have lim : Tendsto (fun a : ℝ => ENNReal.ofReal ((K:ℝ)*a^s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne',mul_zero,ENNReal.ofReal_zero] using
      ((cont.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self ha))).trans (mass x a ha)

theorem conditional_reciprocal (μ : Measure ℝ) {M s t : ℝ} (hM : 0 < M) (hmass : ∀ᵐ x ∂μ,|x| ≤ M)
    (hs : 0 < s) (K : ℝ≥0) (mass : ∀ y a,0 < a → μ (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) (nz : t ≠ 0) :
    ∃ B : ℝ≥0,∀ y r,0 < r → (μ.map (fun x : ℝ => t*x⁻¹)) (ball y r) ≤ ENNReal.ofReal ((B:ℝ)*r^s) := by
  let C := 2*M^2/|t|
  have cp : 0 < C := div_pos (by positivity) (abs_pos.mpr nz)
  refine ⟨⟨(K:ℝ)*C^s,mul_nonneg K.coe_nonneg (Real.rpow_nonneg cp.le s)⟩,?_⟩
  intro y r hr
  let E := (fun x : ℝ => t*x⁻¹) ⁻¹' ball y r ∩ {x | |x| ≤ M ∧ x ≠ 0}
  have ne : ∀ᵐ x ∂μ,x ≠ 0 := by
    change μ {x : ℝ | ¬ x ≠ 0}=0
    simpa using point_null μ hs K mass 0
  have full := hmass.and ne
  have mf : Measurable (fun x : ℝ => t*x⁻¹) := measurable_const.mul measurable_inv
  change (μ.map (fun x : ℝ => t*x⁻¹)) (ball y r) ≤ ENNReal.ofReal ((K:ℝ)*C^s*r^s)
  rw [Measure.map_apply mf measurableSet_ball,← measure_inter_conull full]
  change μ E ≤ ENNReal.ofReal ((K:ℝ)*C^s*r^s)
  rcases E.eq_empty_or_nonempty with empty|⟨z,hz⟩
  · simp [empty]
  have sub : E ⊆ ball z (C*r) := by
    intro x hx
    have hx' : dist (t*x⁻¹) y < r := hx.1
    have hz' : dist (t*z⁻¹) y < r := hz.1
    have hd : |t*(x⁻¹-z⁻¹)| < 2*r := by
      rw [mul_sub,← Real.dist_eq]
      linarith [dist_triangle_right (t*x⁻¹) (t*z⁻¹) y]
    rw [abs_mul] at hd
    have invDist : |x⁻¹-z⁻¹| < 2*r/|t| := (lt_div_iff₀ (abs_pos.mpr nz)).mpr (by linarith only [hd])
    have hmul : |x*z| ≤ M^2 := by rw [abs_mul,sq]; exact mul_le_mul hx.2.1 hz.2.1 (abs_nonneg _) hM.le
    have iden : x-z= -(x*z)*(x⁻¹-z⁻¹) := by field_simp [hx.2.2,hz.2.2]; ring
    change |x-z| < C*r
    rw [iden,abs_mul,abs_neg]
    calc
      _ ≤ M^2*|x⁻¹-z⁻¹| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      _ < M^2*(2*r/|t|) := mul_lt_mul_of_pos_left invDist (sq_pos_of_pos hM)
      _ = _ := by dsimp [C]; ring
  have h := (measure_mono sub).trans (mass z (C*r) (mul_pos cp hr))
  rwa [Real.mul_rpow cp.le hr.le,← mul_assoc] at h

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.conditional_reciprocal
