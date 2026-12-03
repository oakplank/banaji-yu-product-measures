import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The Fourier energy on a frequency interval, in terms of the distance
between two independent samples from the actual input measure. -/

open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate

namespace BanajiYu

/-- The distribution of the difference of two independent samples. -/
noncomputable def differenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun p : ℝ × ℝ => p.1 - p.2)

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (differenceLaw μ) := by
  unfold differenceLaw
  infer_instance

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (differenceLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem charFun_differenceLaw (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (differenceLaw μ) t = (‖charFun μ t‖ ^ 2 : ℝ) := by
  calc
    charFun (differenceLaw μ) t = ∫ p : ℝ × ℝ,
        Complex.exp (t * p.1 * Complex.I) * Complex.exp ((-t) * p.2 * Complex.I)
          ∂μ.prod μ := by
      rw [charFun_apply_real, differenceLaw, integral_map (by fun_prop) (by fun_prop)]
      congr with p
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    _ = charFun μ t * charFun μ (-t) := by
      simpa only [charFun_apply_real, Complex.ofReal_neg] using
        (integral_prod_mul (μ := μ) (ν := μ)
          (fun x : ℝ => Complex.exp (t*x*Complex.I))
          (fun y : ℝ => Complex.exp ((-t)*y*Complex.I)))
    _ = _ := by rw [charFun_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact band identity; the parameter c includes the paper's factor −2π. -/
theorem fourier_band_eq_sinc (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫ t in Metric.ball (0 : ℝ) R, ‖charFun μ (c*t)‖ ^ 2) =
      2*R * ∫ z, Real.sinc (R*(c*z)) ∂differenceLaw μ := by
  have h := integral_charFun_Icc (μ := (differenceLaw μ).map (c * ·)) hR
  simp_rw [charFun_map_mul, charFun_differenceLaw] at h
  rw [intervalIntegral.integral_ofReal, integral_map (by fun_prop) (by fun_prop)] at h
  have hreal := congrArg Complex.re h
  rw [Real.ball_eq_Ioo, zero_sub, zero_add, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self hR.le)]
  simpa using hreal

/-- For 0 ≤ s ≤ 1, the sinc kernel is bounded above by the inverse power.
We handle the value zero separately when integrating against a measure. -/
private theorem sinc_le_rpow_neg {y s : ℝ} (hy : y ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Real.sinc y ≤ |y| ^ (-s) := by
  by_cases h : |y| ≤ 1
  · exact (Real.sinc_le_one y).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hy) h (neg_nonpos.mpr hs))
  · calc
      Real.sinc y ≤ |y|⁻¹ := Real.sinc_le_inv_abs hy
      _ = |y| ^ (-(1 : ℝ)) := (Real.rpow_neg_one _).symm
      _ ≤ |y| ^ (-s) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)

/-- Finite s-energy away from the diagonal implies the Fourier band estimate.
The diagonal hypothesis matters because Lean assigns a finite value to 0^(-s). -/
theorem fourier_band_le_of_pair_energy (μ : Measure ℝ) [IsFiniteMeasure μ]
    {c s R : ℝ} (hc : c ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ 1) (hR : 0 < R)
    (hdiag : ∀ᵐ z ∂differenceLaw μ, z ≠ 0)
    (henergy : Integrable (fun z : ℝ => |z| ^ (-s)) (differenceLaw μ)) :
    (∫ t in Metric.ball (0 : ℝ) R, ‖charFun μ (c*t)‖ ^ 2) ≤
      (2 * |c| ^ (-s) * ∫ z, |z| ^ (-s) ∂differenceLaw μ) * R^(1-s) := by
  rw [fourier_band_eq_sinc μ c hR]
  have hkernel : Integrable (fun z : ℝ => Real.sinc (R*(c*z))) (differenceLaw μ) := by
    exact (integrable_const (1 : ℝ)).mono (by fun_prop)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one (R*(c*z)))
  have hle : (∫ z, Real.sinc (R*(c*z)) ∂differenceLaw μ) ≤
      (R^(-s) * |c|^(-s)) * ∫ z, |z|^(-s) ∂differenceLaw μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hkernel (henergy.const_mul _)
    filter_upwards [hdiag] with z hz
    have h := sinc_le_rpow_neg (mul_ne_zero hR.ne' (mul_ne_zero hc hz)) hs hs'
    simpa only [abs_mul, abs_of_pos hR, Real.mul_rpow hR.le (mul_nonneg (abs_nonneg c)
      (abs_nonneg z)), Real.mul_rpow (abs_nonneg c) (abs_nonneg z), mul_assoc] using h
  calc
    _ ≤ 2*R * ((R^(-s) * |c|^(-s)) * ∫ z, |z|^(-s) ∂differenceLaw μ) := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]; ring

/-- A power bound for the mass of balls rules out an atom at the center. -/
theorem no_atom_of_ball_growth {ν : Measure ℝ} {a C d : ℝ} (hd : 0 < d)
    (hball : ∀ r > 0, ν (Metric.ball a r) ≤ ENNReal.ofReal (C*r^d)) :
    ν {a} = 0 := by
  have hlim : Filter.Tendsto (fun r : ℝ => ENNReal.ofReal (C*r^d))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (C*r^d)) := by
      exact ENNReal.continuous_ofReal.comp (by fun_prop (disch := positivity))
    simpa [Real.zero_rpow hd.ne'] using (hcont.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hr))).trans (hball r hr)

/-- A ball growth exponent strictly above s makes the inverse s-power integrable.
The layer-cake proof works for measures with arbitrary overlaps and no density. -/
theorem integrable_inverse_power_of_ball_growth {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s d C : ℝ} (hs : 0 < s) (hsd : s < d) (hC : 0 ≤ C)
    (hball : ∀ r > 0, ν (Metric.ball 0 r) ≤ ENNReal.ofReal (C*r^d)) :
    Integrable (fun z : ℝ => |z| ^ (-s)) ν := by
  let f (z : ℝ) := |z| ^ (-s)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hpos : 0 ≤ᵐ[ν] f := ae_of_all _ fun z => Real.rpow_nonneg (abs_nonneg z) _
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).2 ?_⟩
  rw [lintegral_eq_lintegral_meas_lt ν hpos hf.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  let tail (t : ℝ) := ν {z | t < f z}
  apply (lintegral_union_le tail (Ioc 0 1) (Ioi 1)).trans_lt
  apply ENNReal.add_lt_top.mpr
  constructor
  · have hbound := lintegral_mono (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (fun t => (measure_mono (subset_univ _) : tail t ≤ ν univ))
    apply hbound.trans_lt
    simp [lintegral_const, measure_lt_top]
  · have hexp : (-s)⁻¹ * d < -1 := by
      rw [inv_neg, neg_mul, neg_lt_neg_iff, ← div_eq_inv_mul]
      exact (one_lt_div hs).2 hsd
    have hi : IntegrableOn (fun t : ℝ => C*t^((-s)⁻¹ * d)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C
    apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal ?_).1 hi.hasFiniteIntegral)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      calc
        tail t ≤ ν (Metric.ball 0 (t^(-s)⁻¹)) := by
          apply measure_mono
          intro z hz
          change t < |z|^(-s) at hz
          have hz0 : z ≠ 0 := by
            intro he
            simp [he, Real.zero_rpow (neg_ne_zero.mpr hs.ne')] at hz
            linarith
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact (Real.lt_rpow_inv_iff_of_neg (abs_pos.mpr hz0) ht0 (neg_lt_zero.mpr hs)).2 hz
        _ ≤ _ := by
          simpa only [← Real.rpow_mul ht0.le] using hball (t^(-s)⁻¹) (Real.rpow_pos_of_pos ht0 _)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

/-- A bound for every input ball also bounds close pairs of independent samples. -/
theorem close_pairs_le_of_ball_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} {M : ℝ≥0∞} (h : ∀ x, μ (Metric.ball x r) ≤ M) :
    differenceLaw μ (Metric.ball 0 r) ≤ M := by
  rw [differenceLaw, Measure.map_apply (by fun_prop) Metric.isOpen_ball.measurableSet,
    Measure.prod_apply_symm ((by fun_prop : Measurable (fun p : ℝ × ℝ => p.1-p.2))
      Metric.isOpen_ball.measurableSet)]
  calc
    _ ≤ ∫⁻ _, M ∂μ := by
      apply lintegral_mono
      intro x
      simpa [Metric.ball, Real.dist_eq] using h x
    _ = M := by simp

/-- Direct control with an atom. The entire band is occupied at every scale. -/
theorem dirac_fourier_band (a c : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ t in Metric.ball (0 : ℝ) R, ‖charFun (Measure.dirac a) (c*t)‖ ^ 2) = 2*R := by
  have hnorm (t : ℝ) : ‖charFun (Measure.dirac a) (c*t)‖ = 1 := by
    rw [charFun_dirac, Complex.norm_exp]
    simp
  simp_rw [hnorm]
  simp [Measure.real, Real.volume_ball, hR.le]

#print axioms charFun_differenceLaw
#print axioms fourier_band_eq_sinc
#print axioms fourier_band_le_of_pair_energy
#print axioms no_atom_of_ball_growth
#print axioms integrable_inverse_power_of_ball_growth
#print axioms close_pairs_le_of_ball_bound
#print axioms dirac_fourier_band

end BanajiYu
