import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Bounded probability densities, measured in spatial and Fourier units. -/

open MeasureTheory Set Real
open scoped FourierTransform ENNReal

namespace BanajiYu.Continue45

noncomputable section

def complexDensity (μ : Measure ℝ) (x : ℝ) : ℂ := ((μ.rnDeriv volume x).toReal:ℝ)

theorem integrable_complexDensity (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (complexDensity μ) :=
  (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := volume)).ofReal

theorem bounded_complexDensity (μ : Measure ℝ) [IsFiniteMeasure μ] {D : ℝ} (hD : 0 ≤ D)
    (bd : μ ≤ ENNReal.ofReal D • volume) :
    μ ≪ volume ∧ MemLp (complexDensity μ) 2 := by
  have ac : μ ≪ volume := by
    intro s hs
    exact le_antisymm ((bd s).trans_eq (by simp [hs])) bot_le
  have less : μ.rnDeriv volume ≤ᵐ[volume] (fun _ => ENNReal.ofReal D) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume)
    intro s _ _
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (bd s)
  refine ⟨ac,(memLp_two_iff_integrable_sq_norm (integrable_complexDensity μ).aestronglyMeasurable).2 ?_⟩
  apply Integrable.mono' ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := volume)).const_mul D)
    ((integrable_complexDensity μ).aestronglyMeasurable.norm.pow 2)
  filter_upwards [less] with x hx
  have ub := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_ofReal hD] at ub
  have lo := ENNReal.toReal_nonneg (a := μ.rnDeriv volume x)
  change ‖‖complexDensity μ x‖^2‖ ≤ D*(μ.rnDeriv volume x).toReal
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [complexDensity,Complex.norm_real,Real.norm_of_nonneg lo,pow_two]
  exact mul_le_mul_of_nonneg_right ub lo

theorem setIntegral_complexDensity (μ : Measure ℝ) [IsFiniteMeasure μ] (ac : μ ≪ volume)
    (s : Set ℝ) : (∫ x in s,complexDensity μ x)=(μ.real s:ℂ) := by
  rw [← Measure.setIntegral_toReal_rnDeriv ac s,← integral_complex_ofReal]
  rfl

theorem fourier_complexDensity (μ : Measure ℝ) [IsFiniteMeasure μ] (ac : μ ≪ volume)
    (t : ℝ) : 𝓕 (complexDensity μ) t=charFun μ (-2*π*t) := by
  rw [Real.fourier_real_eq_integral_exp_smul,charFun_apply_real,← integral_rnDeriv_smul ac]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,Complex.real_smul,complexDensity]
  push_cast
  ring_nf

#print axioms bounded_complexDensity
#print axioms fourier_complexDensity
#print axioms setIntegral_complexDensity

end
end BanajiYu.Continue45
