import FourierSmallBall
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Integrating the true squared Fourier modulus against a Gaussian
equals a positive kernel on the true difference law. -/
namespace BanajiYu.Signed.Bands
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
noncomputable section

abbrev standard := gaussianReal 0 1

theorem gaussian_test (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) :
    (∫ x,‖charFun μ (R*x)‖^2 ∂standard)= ∫ z,Real.exp (-(R*z)^2/2) ∂differenceLaw μ := by
  let f := fun (x y : ℝ) => Complex.exp ((R*x)*y*Complex.I)
  have hint : Integrable (Function.uncurry f) (standard.prod (differenceLaw μ)) := by
    apply (integrable_const (1:ℝ)).mono
    · unfold f Function.uncurry; fun_prop
    · filter_upwards [] with p
      simp [f,Function.uncurry,Complex.norm_exp]
  have commute (x y : ℝ) : f x y=f y x := by unfold f; congr 1; ring
  have left (x : ℝ) : (∫ z,f x z ∂differenceLaw μ)=(‖charFun μ (R*x)‖^2:ℝ) := by
    rw [← charFun_differenceLaw,charFun_apply_real]
    simp only [f,Complex.ofReal_mul]
  have right (z : ℝ) : (∫ x,f z x ∂standard)=(Real.exp (-(R*z)^2/2):ℂ) := by
    calc
      _ = charFun standard (R*z) := by rw [charFun_apply_real]; simp only [f,Complex.ofReal_mul]
      _ = _ := by rw [charFun_gaussianReal,Complex.ofReal_exp]; congr 1; push_cast; ring
  have eqn := integral_integral_swap (f := f) hint
  conv_rhs at eqn => arg 2; ext z; arg 2; ext x; rw [commute x z]
  simp_rw [left,right] at eqn
  apply Complex.ofReal_injective
  simpa only [integral_complex_ofReal] using eqn

def windowConstant := (gaussianPDFReal 0 1 1)⁻¹

theorem windowConstant_pos : 0<windowConstant := inv_pos.mpr (gaussianPDFReal_pos 0 1 1 one_ne_zero)

theorem interval_le_gaussian : (volume : Measure ℝ).restrict (Icc (-1) 1) ≤ ENNReal.ofReal windowConstant • standard := by
  let d := gaussianPDFReal 0 1 1
  have dp : 0<d := gaussianPDFReal_pos 0 1 1 one_ne_zero
  have lower (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : d ≤ gaussianPDFReal 0 1 x := by
    simp only [d,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,one_pow]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h := abs_le.mpr hx
    nlinarith [sq_abs x,pow_le_pow_left₀ (abs_nonneg x) h 2]
  apply Measure.le_iff.mpr
  intro E mE
  rw [Measure.restrict_apply mE,Measure.smul_apply,smul_eq_mul,gaussianReal_apply _ (by norm_num : (1:ℝ≥0)≠0)]
  let B := E ∩ Icc (-1:ℝ) 1
  have mB : MeasurableSet B := mE.inter measurableSet_Icc
  calc
    _ = ∫⁻ _x in B,(1:ℝ≥0∞) := by simp [B]
    _ ≤ ∫⁻ x in B,ENNReal.ofReal windowConstant*gaussianPDF 0 1 x := by
      apply setLIntegral_mono' mB
      intro x hx
      rw [gaussianPDF_def,← ENNReal.ofReal_mul windowConstant_pos.le,← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      change 1 ≤ d⁻¹*gaussianPDFReal 0 1 x
      rw [← inv_mul_cancel₀ dp.ne']
      exact mul_le_mul_of_nonneg_left (lower x hx.2) (inv_nonneg.mpr dp.le)
    _ ≤ ∫⁻ x in E,ENNReal.ofReal windowConstant*gaussianPDF 0 1 x := lintegral_mono_set inf_le_left
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem gaussian_band (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ} (hp : 0<R) :
    (∫ t in Metric.ball (0:ℝ) R,‖charFun μ t‖^2) ≤
      R*windowConstant*(∫ z,Real.exp (-(R*z)^2/2) ∂differenceLaw μ) := by
  let f := fun t : ℝ => ‖charFun μ (R*t)‖^2
  have mf : Continuous f := ((continuous_charFun.comp (continuous_const.mul continuous_id)).norm).pow 2
  have bound (t) : f t≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_one (R*t) (μ := μ)) 2
  have int : Integrable f (ENNReal.ofReal windowConstant • standard) :=
    ((integrable_const (μ := standard) (1:ℝ)).mono' mf.aestronglyMeasurable (Filter.Eventually.of_forall fun t =>
      (Real.norm_of_nonneg (sq_nonneg _)).le.trans (bound t))).smul_measure ENNReal.ofReal_ne_top
  have test := integral_mono_measure interval_le_gaussian (Filter.Eventually.of_forall (fun t => sq_nonneg (‖charFun μ (R*t)‖))) int
  rw [integral_smul_measure,ENNReal.toReal_ofReal windowConstant_pos.le,smul_eq_mul] at test
  change (∫ t in Icc (-1:ℝ) 1,‖charFun μ (R*t)‖^2) ≤ windowConstant*∫ t,‖charFun μ (R*t)‖^2 ∂standard at test
  rw [gaussian_test] at test
  let g := fun t : ℝ => ‖charFun μ t‖^2
  have scale : (∫ z in Icc (-1:ℝ) 1,g (z*R)) = R⁻¹*(∫ z in Metric.ball (0:ℝ) R,g z) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_right _ hp.ne',smul_eq_mul,neg_one_mul,one_mul,
      intervalIntegral.integral_of_le (neg_le_self hp.le),integral_Ioc_eq_integral_Ioo,Real.ball_eq_Ioo,zero_sub,zero_add]
  have clean : (∫ z in Icc (-1:ℝ) 1,g (z*R)) ≤ windowConstant*(∫ z,Real.exp (-(R*z)^2/2) ∂differenceLaw μ) := by
    simpa only [g,mul_comm R] using test
  rw [scale] at clean
  have h := mul_le_mul_of_nonneg_left clean hp.le
  rwa [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,← mul_assoc] at h

end
end BanajiYu.Signed.Bands

#print axioms BanajiYu.Signed.Bands.gaussian_test
#print axioms BanajiYu.Signed.Bands.gaussian_band
