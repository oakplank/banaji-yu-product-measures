import GaussianWindow
import GaussianCells

/-! A single interval estimate bounds the true frequency energy at every
higher frequency scale. Its cost grows linearly with the bandwidth. -/
namespace BanajiYu.Signed.Bands
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

def energyConstant := windowConstant*gaussianCellSum
theorem energyConstant_pos : 0<energyConstant := mul_pos windowConstant_pos gaussianCellSum_pos

def spectralEnergy (μ : Measure ℝ) := (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (‖charFun μ t‖^2))
theorem energy_apply (μ : Measure ℝ) {B : Set ℝ} (mB : MeasurableSet B) :
    spectralEnergy μ B=∫⁻ t in B,ENNReal.ofReal (‖charFun μ t‖^2) := withDensity_apply _ mB

theorem single_scale_band (μ : Measure ℝ) [IsProbabilityMeasure μ] {Y r M : ℝ}
    (hY : 0<Y) (scale : 1/2≤Y*r) (hM : 0≤M)
    (window : ∀ y : ℝ,μ {x | |x-y|≤r} ≤ ENNReal.ofReal M) :
    spectralEnergy μ (Metric.ball 0 Y) ≤ ENNReal.ofReal (energyConstant*Y*M) := by
  let f := fun t : ℝ => ‖charFun μ t‖^2
  have mf : Continuous f := continuous_charFun.norm.pow 2
  have it : IntegrableOn f (Metric.ball (0:ℝ) Y) :=
    (mf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℝ) Y)).mono_set Metric.ball_subset_closedBall
  have bd := (gaussian_band μ hY).trans (mul_le_mul_of_nonneg_left (gaussian_mass μ hY scale hM window)
    (mul_nonneg hY.le windowConstant_pos.le))
  rw [energy_apply μ Metric.isOpen_ball.measurableSet,← ofReal_integral_eq_lintegral_ofReal it
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (bd.trans_eq (by dsimp [energyConstant]; ring))

theorem energy_dominated {μ ν : Measure ℝ} {B : Set ℝ} (mB : MeasurableSet B) {v : ℝ}
    (bound : ∀ t∈B,‖charFun μ t‖ ≤ v*‖charFun ν t‖) :
    spectralEnergy μ B ≤ ENNReal.ofReal (v^2)*spectralEnergy ν B := by
  rw [energy_apply μ mB,energy_apply ν mB,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mB] with t ht
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (bound t ht) 2)

end
end BanajiYu.Signed.Bands

#print axioms BanajiYu.Signed.Bands.single_scale_band
#print axioms BanajiYu.Signed.Bands.energy_dominated
