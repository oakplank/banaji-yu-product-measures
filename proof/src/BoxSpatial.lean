import SpatialEnergy
import BoxMultiplier

/-! Bound the signed change of two actual box averages on every measurable
set. All spectral energy uses the same characteristic function and multiplier. -/

open MeasureTheory Set Real
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

theorem box_convolution_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    μ ∗ centeredBox r ≤ ENNReal.ofReal (1/(2*r)) • volume := by
  let := centeredBox_probability hr
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.conv,Measure.map_apply measurable_add hs,Measure.prod_apply (measurable_add hs)]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (1/(2*r))*volume s ∂μ := by
      apply lintegral_mono
      intro x
      change centeredBox r ((x+·) ⁻¹' s) ≤ _
      rw [centeredBox,Measure.smul_apply,smul_eq_mul,← measure_preimage_add volume x s]
      exact mul_le_mul_right (Measure.restrict_le_self ((x+·) ⁻¹' s)) _
    _ = _ := by simp

theorem box_convolution_carried (μ : Measure ℝ) [IsProbabilityMeasure μ] {H r : ℝ}
    (carried : ∀ᵐ x ∂μ, |x| ≤ H) (hr : 0 < r) (r1 : r ≤ 1) :
    ∀ᵐ z ∂(μ ∗ centeredBox r), z ∈ Icc (-(H+1)) (H+1) := by
  let := centeredBox_probability hr
  have noise : ∀ᵐ y ∂centeredBox r, y ∈ Ioc (-r) r :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  apply (ae_map_iff (p := fun z => z ∈ Icc (-(H+1)) (H+1)) measurable_add.aemeasurable measurableSet_Icc).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurable_add measurableSet_Icc)).mpr
  filter_upwards [carried] with x hx
  filter_upwards [noise] with y hy
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem box_set_difference (μ : Measure ℝ) [IsProbabilityMeasure μ] {H r Q : ℝ}
    (H0 : 0 ≤ H) (carried : ∀ᵐ x ∂μ, |x| ≤ H) (hr : 0 < r) (r1 : r ≤ 1) (Q0 : 0 ≤ Q)
    (energy : (∫⁻ t,ENNReal.ofReal (‖charFun μ t‖^2*(boxMultiplier (r*t))^2)) ≤ ENNReal.ofReal Q)
    {s : Set ℝ} (hs : MeasurableSet s) :
    |(μ ∗ centeredBox r).real s-(μ ∗ centeredBox (r/2)).real s|^2 ≤
      (2*(H+1))*((1/(2*π))*Q) := by
  let := centeredBox_probability hr
  let := centeredBox_probability (half_pos hr)
  let α := μ ∗ centeredBox r
  let β := μ ∗ centeredBox (r/2)
  let g (t : ℝ) := ‖charFun α t-charFun β t‖^2
  let K := Icc (-(H+1)) (H+1)
  have nonneg (t) : 0 ≤ g t := sq_nonneg _
  have gc : Continuous g := (continuous_charFun.sub continuous_charFun).norm.pow 2
  have eq (t : ℝ) : g t=‖charFun μ t‖^2*(boxMultiplier (r*t))^2 := by
    dsimp [g,α,β]
    rw [charFun_conv,charFun_conv,← mul_sub,charFun_box_difference hr,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have bound : (∫⁻ t,ENNReal.ofReal (g t)) ≤ ENNReal.ofReal Q := by simpa only [eq] using energy
  have integ : Integrable g := ⟨gc.aestronglyMeasurable,(hasFiniteIntegral_iff_norm g).2 (by
    simpa only [Real.norm_of_nonneg (nonneg _)] using bound.trans_lt ENNReal.ofReal_lt_top)⟩
  have realbd : (∫ t,g t) ≤ Q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall nonneg) gc.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal Q0)
  have kfin : volume K ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  have ksize : volume.real K=2*(H+1) := by
    rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have kk : volume (K ∩ s) ≠ ∞ := (measure_mono (inter_subset_left (s := K) (t := s))).trans_lt kfin.lt_top |>.ne
  have st := measure_difference_energy α β (by positivity) (by positivity) (box_convolution_bounded μ hr)
    (box_convolution_bounded μ (half_pos hr)) integ (measurableSet_Icc.inter hs) kk
  have supportα := box_convolution_carried μ carried hr r1
  have supportβ := box_convolution_carried μ carried (half_pos hr) (by linarith)
  have rex (law : Measure ℝ) (sup : ∀ᵐ z ∂law, z ∈ K) : law.real (K ∩ s)=law.real s :=
    congrArg ENNReal.toReal (law.measure_inter_eq_of_ae sup)
  change |α.real (K ∩ s)-β.real (K ∩ s)|^2 ≤ volume.real (K ∩ s)*(1/(2*π)*(∫ t,g t)) at st
  rw [rex α supportα,rex β supportβ] at st
  have g0 : 0 ≤ ∫ t,g t := MeasureTheory.integral_nonneg (fun t => nonneg t)
  exact st.trans (mul_le_mul ((measureReal_mono inter_subset_left kfin).trans_eq ksize)
    (mul_le_mul_of_nonneg_left realbd (by positivity)) (by positivity) (by positivity))

#print axioms box_convolution_bounded
#print axioms box_convolution_carried
#print axioms box_set_difference

end
end BanajiYu.Continue45
