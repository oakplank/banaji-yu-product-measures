import FourierPairs
import ProductMeasures
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace BanajiYu

/-- Interchange the sampling law and the frequency window. Both sides are
integrals of nonnegative functions, including for atomic input laws. -/
theorem two_copy_fourier_duality (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) :
    (∫ z, ‖charFun ν (t*z)‖^2 ∂differenceLaw μ) =
      ∫ z, ‖charFun μ (t*z)‖^2 ∂differenceLaw ν := by
  let f (x y : ℝ) : ℂ := Complex.exp ((t*x)*y*Complex.I)
  have hint : Integrable (Function.uncurry f) ((differenceLaw μ).prod (differenceLaw ν)) := by
    apply (integrable_const (1:ℝ)).mono
    · unfold f Function.uncurry; fun_prop
    · filter_upwards [] with p
      simp [f, Function.uncurry, Complex.norm_exp]
  have hcomm (x y : ℝ) : f x y = f y x := by unfold f; congr 1; ring
  have hinner (ξ : Measure ℝ) [IsFiniteMeasure ξ] (x : ℝ) :
      (∫ y, f x y ∂differenceLaw ξ) = (‖charFun ξ (t*x)‖^2 : ℝ) := by
    rw [← charFun_differenceLaw, charFun_apply_real]
    simp only [f, Complex.ofReal_mul]
  have h := integral_integral_swap (f := f) hint
  conv_rhs at h => arg 2; ext y; arg 2; ext x; rw [hcomm x y]
  simp_rw [hinner] at h
  apply Complex.ofReal_injective
  simpa only [integral_complex_ofReal] using h

private noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

/-- The difference of two uniform unit-interval samples has density bounded
by one and is carried by the centered interval of radius one. -/
private theorem difference_unit_le :
    differenceLaw unitLaw ≤ (volume : Measure ℝ).restrict (Icc (-1) 1) := by
  have hle : differenceLaw unitLaw ≤ volume := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [differenceLaw, Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm
      ((by fun_prop : Measurable (fun p : ℝ × ℝ => p.1-p.2)) hs)]
    calc
      _ ≤ ∫⁻ _ : ℝ, volume s ∂unitLaw := by
        apply lintegral_mono
        intro y
        change unitLaw ((fun x : ℝ => x-y) ⁻¹' s) ≤ volume s
        have htr : volume ((fun x : ℝ => x-y) ⁻¹' s) = volume s := by
          simp only [sub_eq_add_neg, measure_preimage_add_right]
        exact (Measure.restrict_le_self _).trans_eq htr
      _ = _ := by simp
  have hfull : ∀ᵐ z ∂differenceLaw unitLaw, z ∈ Icc (-1:ℝ) 1 := by
    apply (ae_map_iff (f := fun p : ℝ × ℝ => p.1-p.2) (p := fun z : ℝ => z ∈ Icc (-1) 1)
      (by fun_prop) measurableSet_Icc).2
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1-p.2 ∈ Icc (-1) 1)
      ((measurable_fst.sub measurable_snd) measurableSet_Icc)).2
    have h : ∀ᵐ x ∂unitLaw, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [h] with x hx
    filter_upwards [h] with y hy
    exact ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  calc
    _ = (differenceLaw unitLaw).restrict (Icc (-1) 1) := (Measure.restrict_eq_self_of_ae_mem hfull).symm
    _ ≤ _ := Measure.restrict_mono_measure hle _

/-- The Fourier integral on a single physical frequency band bounds the
probability of a close input pair at the inverse scale. -/
theorem close_pairs_le_rescaled_fourier_band :
    ∃ δ > (0:ℝ), ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ), t ≠ 0 →
      (differenceLaw μ).real (Metric.ball 0 (δ/|t|)) / 4 ≤
        ∫ z in Icc (-1:ℝ) 1, ‖charFun μ (t*z)‖^2 := by
  have hnear : ∀ᶠ x in 𝓝 (0:ℝ), (1:ℝ)/2 < ‖charFun unitLaw x‖ :=
    ((continuous_charFun (μ := unitLaw)).norm.tendsto 0).eventually_const_lt (by norm_num [Measure.real])
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,?_⟩
  intro μ _ t ht
  let b := Metric.ball (0:ℝ) (δ/|t|)
  have hint : Integrable (fun z : ℝ => ‖charFun unitLaw (t*z)‖^2) (differenceLaw μ) := by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    filter_upwards [] with z
    change |‖charFun unitLaw (t*z)‖^2| ≤ |(1:ℝ)|
    rw [abs_of_nonneg (sq_nonneg (‖charFun unitLaw (t*z)‖)), abs_one]
    exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one (μ := unitLaw) (t*z))
  calc
    (differenceLaw μ).real b / 4 = ∫ _ in b, (1:ℝ)/4 ∂differenceLaw μ := by
      rw [setIntegral_const, smul_eq_mul]; ring
    _ ≤ ∫ z in b, ‖charFun unitLaw (t*z)‖^2 ∂differenceLaw μ := by
      apply setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn Metric.isOpen_ball.measurableSet
      intro z hz
      have hz' : |z| < δ/|t| := by simpa [b, Metric.mem_ball, Real.dist_eq] using hz
      have he : t*z ∈ Metric.ball 0 δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_mul, mul_comm] using (lt_div_iff₀ (abs_pos.mpr ht)).mp hz'
      have hn := hgood he
      change (1:ℝ)/2 < ‖charFun unitLaw (t*z)‖ at hn
      nlinarith [sq_nonneg (‖charFun unitLaw (t*z)‖-1/2)]
    _ ≤ ∫ z, ‖charFun unitLaw (t*z)‖^2 ∂differenceLaw μ :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hint
    _ = ∫ z, ‖charFun μ (t*z)‖^2 ∂differenceLaw unitLaw := two_copy_fourier_duality μ unitLaw t
    _ ≤ _ := integral_mono_measure difference_unit_le (ae_of_all _ fun _ => sq_nonneg _)
      ((((continuous_charFun (μ := μ)).comp (continuous_const.mul continuous_id)).norm).pow 2).integrableOn_Icc

#print axioms two_copy_fourier_duality
#print axioms close_pairs_le_rescaled_fourier_band

/-- In the original paper's coordinates: set c to −2π and the right-hand side
is precisely its Fourier integral (2.1). One constant works for every input. -/
theorem close_pairs_le_fourier_band :
    ∃ δ > (0:ℝ), ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] {c R : ℝ}, c ≠ 0 → 0 < R →
      R * (differenceLaw μ).real (Metric.ball 0 (δ/(|c| * R))) / 4 ≤
        ∫ z in Metric.ball (0:ℝ) R, ‖charFun μ (c*z)‖^2 := by
  obtain ⟨δ,hδ,h⟩ := close_pairs_le_rescaled_fourier_band
  refine ⟨δ,hδ,?_⟩
  intro μ _ c R hc hR
  let f (x : ℝ) := ‖charFun μ (c*x)‖^2
  have hscale : (∫ z in Icc (-1:ℝ) 1, f (z*R)) =
      R⁻¹ * ∫ z in Metric.ball (0:ℝ) R, f z := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_right _ hR.ne', smul_eq_mul, neg_one_mul, one_mul,
      intervalIntegral.integral_of_le (neg_le_self hR.le), integral_Ioc_eq_integral_Ioo,
      Real.ball_eq_Ioo, zero_sub, zero_add]
  have hμ := h μ (c*R) (mul_ne_zero hc hR.ne')
  rw [abs_mul, abs_of_pos hR] at hμ
  have h' : (differenceLaw μ).real (Metric.ball 0 (δ/(|c| * R))) / 4 ≤
      R⁻¹ * ∫ z in Metric.ball (0:ℝ) R, f z := by
    rw [← hscale]
    simpa only [f, mul_assoc, mul_comm R] using hμ
  have hh := mul_le_mul_of_nonneg_left h' hR.le
  rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hh
  exact (by simpa only [mul_div_assoc] using hh)

#print axioms close_pairs_le_fourier_band

/-- Every exponent strictly below the paper's Fourier correlation dimension
gives a close-pair power bound at every sufficiently small positive scale. -/
theorem close_pair_growth_of_lt_correlationDimension (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) (hκ : s < lowerCorrelationDimension μ) :
    ∃ B > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r > 0, r ≤ r₀ →
      (differenceLaw μ).real (Metric.ball 0 r) ≤ B*r^s := by
  let c : ℝ := -(2*Real.pi)
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  obtain ⟨t,hst,C,hC,T,hT,hF⟩ : ∃ t, s < t ∧ ∃ C > (0:ℝ), ∃ T > (0:ℝ), ∀ R ≥ T,
      (∫ x in Metric.ball (0:ℝ) R, ‖charFun μ (c*x)‖^2) ≤ C*R^(1-t) := by
    by_contra hn
    apply hκ.not_ge
    apply Real.sSup_le _ hs
    intro t ht
    exact le_of_not_gt fun hst => hn ⟨t,hst,ht.2.2⟩
  obtain ⟨δ,hδ,h⟩ := close_pairs_le_fourier_band
  let a := δ/|c|
  have ha : 0 < a := div_pos hδ (abs_pos.mpr hc)
  have hM : 0 < max 1 T := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨4*C*(a⁻¹)^s, by positivity, a/(max 1 T), div_pos ha hM, ?_⟩
  intro r hr hsmall
  let R := a/r
  have hR : 0 < R := div_pos ha hr
  have hMR : max 1 T ≤ R := (le_div_iff₀ hr).2
    (by simpa only [mul_comm] using (le_div_iff₀ hM).mp hsmall)
  have hcut : δ/(|c| * R) = r := by
    dsimp [R,a]
    field_simp [hr.ne', hδ.ne', (abs_pos.mpr hc).ne']
  have hpair := (h μ hc hR).trans (hF R ((le_max_right _ _).trans hMR))
  have weaker : R^(1-t) ≤ R^(1-s) := Real.rpow_le_rpow_of_exponent_le
    ((le_max_left _ _).trans hMR) (by linarith)
  have hbound := hpair.trans (mul_le_mul_of_nonneg_left weaker hC.le)
  rw [hcut, sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one] at hbound
  have hmass : (differenceLaw μ).real (Metric.ball 0 r) ≤ 4*C*R^(-s) := by
    apply le_of_mul_le_mul_left (a := R) _ hR
    linarith only [hbound]
  have hpow : R^(-s) = (a⁻¹)^s*r^s := by
    rw [Real.rpow_neg_eq_inv_rpow]
    have he : R⁻¹ = a⁻¹*r := by dsimp [R]; rw [inv_div, div_eq_inv_mul]
    rw [he, Real.mul_rpow (inv_nonneg.mpr ha.le) hr.le]
  simpa only [hpow, mul_assoc] using hmass

#print axioms close_pair_growth_of_lt_correlationDimension

end BanajiYu
