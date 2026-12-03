import AffinePlancherel
import DensityFourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Convert a characteristic-function difference to a spatial set bound.
Both measures can have discontinuous bounded densities. -/

open MeasureTheory Set Real
open scoped FourierTransform ENNReal ComplexInnerProductSpace

namespace BanajiYu.Continue45

noncomputable section

private theorem integral_fourier_difference {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (t : ℝ) : 𝓕 (f-g) t=𝓕 f t-𝓕 g t := by
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (f-g) t=
    VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f t-
    VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g t
  simp only [VectorFourier.fourierIntegral,Pi.sub_apply,smul_sub]
  apply integral_sub
  · exact (VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar continuous_inner t).2 hf
  · exact (VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar continuous_inner t).2 hg

theorem spatial_set_energy {f : ℝ → ℂ} (hf : MemLp f 2) {s : Set ℝ} (hs : MeasurableSet s)
    (finite : volume s ≠ ∞) :
    ‖∫ x in s,f x‖^2 ≤ volume.real s*(∫ x,‖f x‖^2) := by
  let u := indicatorConstLp 2 hs finite (1:ℂ)
  let z := hf.toLp f
  have mass : inner ℂ u z=∫ x in s,f x := by
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp)
  have normu : ‖u‖^2=volume.real s := by
    rw [@norm_sq_eq_re_inner ℂ]
    have eq := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) hs hs finite finite
    rw [Set.inter_self] at eq
    exact congrArg Complex.re eq
  have normz : ‖z‖^2=∫ x,‖f x‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ]
    exact congrArg Complex.re (density_inner_energy f hf).symm
  rw [← mass,← normu,← normz,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u z) 2

/-- The frequency variable uses the characteristic-function convention.
The exact conversion factor is 1/(2π). -/
theorem measure_difference_energy (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (left : μ ≤ ENNReal.ofReal D • volume) (right : ν ≤ ENNReal.ofReal E • volume)
    (finiteEnergy : Integrable (fun t => ‖charFun μ t-charFun ν t‖^2))
    {s : Set ℝ} (hs : MeasurableSet s) (finite : volume s ≠ ∞) :
    |μ.real s-ν.real s|^2 ≤ volume.real s*((1/(2*π))*(∫ t,‖charFun μ t-charFun ν t‖^2)) := by
  obtain ⟨ac,hμ⟩ := bounded_complexDensity μ hD left
  obtain ⟨bc,hν⟩ := bounded_complexDensity ν hE right
  let f := complexDensity μ-complexDensity ν
  let φ := fun t => charFun μ t-charFun ν t
  let a := -2*π
  have a0 : a ≠ 0 := by dsimp [a]; positivity
  have int : Integrable f := (integrable_complexDensity μ).sub (integrable_complexDensity ν)
  have hf : MemLp f 2 := hμ.sub hν
  have trans : 𝓕 f=fun t => φ (a*t) := by
    funext t
    dsimp only [f,φ,a]
    rw [integral_fourier_difference (integrable_complexDensity μ) (integrable_complexDensity ν),
      fourier_complexDensity μ ac,fourier_complexDensity ν bc]
  have cont : Continuous (𝓕 f) := by
    rw [trans]
    exact ((continuous_charFun (μ := μ)).sub (continuous_charFun (μ := ν))).comp (continuous_const.mul continuous_id)
  have hF : MemLp (𝓕 f) 2 := (memLp_two_iff_integrable_sq_norm cont.aestronglyMeasurable).2 (by
    rw [trans]; exact finiteEnergy.comp_mul_left' a0)
  have pl := integral_plancherel int hf hF
  rw [trans] at pl
  have changeScale := Measure.integral_comp_mul_left (fun t => ‖φ t‖^2) a
  have factor : |a⁻¹|=1/(2*π) := by dsimp [a]; rw [abs_inv,abs_mul,abs_neg,abs_of_pos pi_pos]; norm_num [one_div]
  rw [factor,smul_eq_mul] at changeScale
  have mass : (∫ x in s,f x)=((μ.real s-ν.real s:ℝ):ℂ) := by
    change (∫ x in s,complexDensity μ x-complexDensity ν x)=_
    rw [integral_sub (integrable_complexDensity μ).integrableOn (integrable_complexDensity ν).integrableOn,
      setIntegral_complexDensity μ ac,setIntegral_complexDensity ν bc,Complex.ofReal_sub]
  have st := spatial_set_energy hf hs finite
  rw [mass,Complex.norm_real,Real.norm_eq_abs,pl,changeScale] at st
  exact st

#print axioms spatial_set_energy
#print axioms measure_difference_energy

end
end BanajiYu.Continue45
