import SingleScaleBand
import BoxBands
import BoxSpatial

/-! The actual box multiplier uses every upper dyadic annulus. One
interval estimate on the independent thick law controls all of them. -/
namespace BanajiYu.Signed.Bands
open Set MeasureTheory ProbabilityTheory Continue45
open scoped ENNReal Convolution
noncomputable section

def bandCost (U V T v M : ℝ) :=
  ((V/U)^4+4*v^2+36*(U/T)^2)*(energyConstant*T*M)

theorem three_band_energy (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U V T r M v : ℝ} (hU : 0<U) (hV : 0<V) (vt : V≤T) (hr : 0≤r) (scale : 1/2≤T*r) (hM : 0≤M)
    (window : ∀ y : ℝ,ν {x | |x-y|≤r} ≤ ENNReal.ofReal M)
    (all : ∀ t,‖charFun μ t‖≤‖charFun ν t‖)
    (middle : ∀ t∈frequencyAnnulus V T,‖charFun μ t‖≤v*‖charFun ν t‖) :
    (∫⁻ t,ENNReal.ofReal (‖charFun μ t‖^2*(boxMultiplier (t/U))^2))≤ENNReal.ofReal (bandCost U V T v M) := by
  let W := energyConstant*T*M
  have tp : 0<T := hV.trans_le vt
  have wp : 0≤W := mul_nonneg (mul_nonneg energyConstant_pos.le tp.le) hM
  have energy (Y : ℝ) (hy : T≤Y) :
      spectralEnergy μ (Metric.ball 0 Y)≤ENNReal.ofReal (energyConstant*Y*M) := by
    have b := energy_dominated (μ := μ) (ν := ν) (B := Metric.ball 0 Y) Metric.isOpen_ball.measurableSet
      (v := 1) (fun t _ => by simpa only [one_mul] using all t)
    simpa only [one_pow,ENNReal.ofReal_one,one_mul] using
      b.trans (mul_le_mul_right (single_scale_band ν (tp.trans_le hy) (scale.trans (mul_le_mul_of_nonneg_right hy hr)) hM window) _)
  have mA : MeasurableSet (frequencyAnnulus V T) :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_lt continuous_abs.measurable measurable_const)
  have sub : frequencyAnnulus V T ⊆ Metric.ball 0 T := fun t ht => Metric.mem_ball.mpr
    (by simpa only [Real.dist_eq,sub_zero] using ht.2)
  have mid : spectralEnergy μ (frequencyAnnulus V T)≤ENNReal.ofReal (v^2*W) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact (energy_dominated mA middle).trans (mul_le_mul_right ((measure_mono sub).trans (single_scale_band ν tp scale hM window)) _)
  have low : spectralEnergy μ (Metric.ball 0 V)≤ENNReal.ofReal W :=
    (measure_mono (Metric.ball_subset_ball vt)).trans (energy T le_rfl)
  have high (a : ℕ) : spectralEnergy μ (Metric.ball 0 ((2:ℝ)^(a+1)*T))≤ENNReal.ofReal ((2:ℝ)^(a+1)*W) := by
    have ge : T≤(2:ℝ)^(a+1)*T := le_mul_of_one_le_left tp.le (one_le_pow₀ (by norm_num))
    exact (energy _ ge).trans_eq (congrArg ENNReal.ofReal (by dsimp [W]; ring))
  have box := box_three_bands (spectralEnergy μ) hU hV tp wp (mul_nonneg (sq_nonneg v) wp) wp low mid high
  have mf : Measurable (fun t : ℝ => ENNReal.ofReal (‖charFun μ t‖^2)) :=
    (continuous_charFun.norm.pow 2).measurable.ennreal_ofReal
  have mg : Measurable (fun t : ℝ => ENNReal.ofReal ((boxMultiplier (t/U))^2)) := by
    unfold boxMultiplier; fun_prop
  rw [spectralEnergy,lintegral_withDensity_eq_lintegral_mul _ mf mg] at box
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (sq_nonneg _)] at box
  exact box.trans_eq (congrArg ENNReal.ofReal (by dsimp [bandCost,W]; ring))

theorem three_band_box (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U V T r M v H : ℝ} (u : 1≤U) (hV : 0<V) (vt : V≤T) (hr : 0≤r) (scale : 1/2≤T*r) (hM : 0≤M)
    (window : ∀ y : ℝ,ν {x | |x-y|≤r} ≤ ENNReal.ofReal M)
    (all : ∀ t,‖charFun μ t‖≤‖charFun ν t‖)
    (middle : ∀ t∈frequencyAnnulus V T,‖charFun μ t‖≤v*‖charFun ν t‖)
    (hH : 0≤H) (support : ∀ᵐ x ∂μ,|x|≤H) {E : Set ℝ} (mE : MeasurableSet E) :
    |(μ ∗ centeredBox U⁻¹).real E-(μ ∗ centeredBox (U⁻¹/2)).real E|^2 ≤
      (2*(H+1))*((1/(2*Real.pi))*bandCost U V T v M) := by
  have up : 0<U := zero_lt_one.trans_le u
  have tp : 0<T := hV.trans_le vt
  have wp := energyConstant_pos
  have nn : 0≤bandCost U V T v M := by unfold bandCost; positivity
  apply box_set_difference μ hH support (inv_pos.mpr up) (inv_le_one_of_one_le₀ u) nn _ mE
  simpa only [div_eq_inv_mul] using three_band_energy μ ν up hV vt hr scale hM window all middle

end
end BanajiYu.Signed.Bands

#print axioms BanajiYu.Signed.Bands.three_band_energy
#print axioms BanajiYu.Signed.Bands.three_band_box
