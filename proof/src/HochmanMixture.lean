import PrefixRowEntropy
import HochmanVocabulary
import FractalGeometry.Hochman.Bridge
import ExactOverlaps.Entropy.DyadicMixture
import ExactOverlaps.Entropy.ConvolutionBounds

/-! Concavity of the fine-minus-coarse entropy on the actual stopped law.
This carries the gain for each normalized row back to its physical mixture. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter FractalGeometry.Hochman
open scoped ENNReal BigOperators MeasureTheory
noncomputable section

private lemma supported (ν : ProbabilityMeasure ℝ) {R : ℝ} (h : ∀ᵐ x ∂(ν : Measure ℝ), |x| ≤ R) :
    ExactOverlaps.Entropy.HasBoundedSupport ν :=
  ⟨-R,R,h.mono fun _ hx => abs_le.mp hx⟩

theorem conv_bits_baseline (ξ θ : Measure ℝ) [IsProbabilityMeasure ξ] [IsProbabilityMeasure θ]
    {A R : ℝ} (hξ : ∀ᵐ x ∂ξ, |x| ≤ A) (hθ : ∀ᵐ x ∂θ, |x| ≤ R) (m : ℕ) :
    dyadicBits θ m-1 ≤ dyadicBits (ξ ∗ θ) m := by
  have h := ExactOverlaps.Entropy.dyadicEntropy_right_le_convolution_add_log_two (toPM ξ) (toPM θ)
    (supported (toPM ξ) hξ) (supported (toPM θ) hθ) (m:ℤ)
  simp only [kDyadicEntropy_eq,ExactOverlaps.Entropy.realConvolution_toMeasure,toPM_coe,← bits_vocabulary] at h
  apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
  linarith

theorem bits_increment_mixture {I : Type*} [Fintype I] (w : PMF I) (ν : I → ProbabilityMeasure ℝ)
    (hν : ∀ i, ExactOverlaps.Entropy.HasBoundedSupport (ν i))
    (μ : ProbabilityMeasure ℝ) (hμ : ExactOverlaps.Entropy.HasBoundedSupport μ)
    (hmix : (μ : Measure ℝ) = ∑ i, w i • (ν i : Measure ℝ)) (j m : ℕ) :
    (∑ i, (w i).toReal * (dyadicBits (ν i) (j+m) - dyadicBits (ν i) j)) ≤
      dyadicBits μ (j+m) - dyadicBits μ j := by
  have h := ExactOverlaps.Entropy.average_dyadicEntropy_increment_le_of_measure_eq w ν hν μ hμ hmix (j:ℤ) m
  rw [← Int.natCast_add] at h
  simp only [kDyadicEntropy_eq,← bits_vocabulary,← sub_mul,← mul_assoc,← sum_mul] at h
  exact (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp h

/-- The true coarse/fine increment dominates the weighted *physical* fine
entropies of all stopped rows, up to a uniform constant in nats. -/
theorem stopped_increment (π θ : Measure ℝ) [IsProbabilityMeasure π] [IsProbabilityMeasure θ]
    {s A T R : ℝ} (hs : 0 < s) (j m : ℕ) (hstop : s ≤ mesh j) (hA : mesh j ≤ A*s)
    (hπ : ∀ᵐ x ∂π, |x| ≤ R) (hθ : ∀ᵐ x ∂θ, |x| ≤ T) :
    let w := coarseWeights π R hπ j
    let out := physicalSum π θ s
    let Y := fun i : cells R j => toPhysical ((rowInput π s j i.val) ∗ θ) s (i.val*mesh j)
    (∑ i, (w i).toReal*(dyadicBits (Y i) (j+m)*Real.log 2)) ≤
      (dyadicBits out (j+m)-dyadicBits out j)*Real.log 2 + (Real.log (2*(⌈A+T⌉₊:ℝ)+1)+4) := by
  let I := cells R j
  let w := coarseWeights π R hπ j
  let out := physicalSum π θ s
  let Y (i : I) := toPhysical ((rowInput π s j i.val) ∗ θ) s (i.val*mesh j)
  let C := Real.log (2*(⌈A+T⌉₊:ℝ)+1)+4
  let V (i : I) : ProbabilityMeasure ℝ := ⟨Y i,by
    let inst := row_input_prob π s j i.val
    unfold Y toPhysical
    infer_instance⟩
  let U : ProbabilityMeasure ℝ := ⟨out,by unfold out physicalSum; infer_instance⟩
  have supV (i : I) : ExactOverlaps.Entropy.HasBoundedSupport (V i) := by
    have h := row_conv_support π θ hs j i.val hA hθ
    apply supported (R := |(i.val:ℝ)*mesh j|+|s| * (A+T))
    apply (ae_map_iff (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr
    exact h.mono fun x hx => (abs_add_le ..).trans (add_le_add le_rfl (by
      change |s*x| ≤ |s| * (A+T)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg s)))
  have supU : ExactOverlaps.Entropy.HasBoundedSupport U := by
    apply supported (R := R+|s| * T)
    have mf : Measurable (fun z : ℝ × ℝ => z.1+s*z.2) := measurable_fst.add (measurable_const.mul measurable_snd)
    apply (ae_map_iff mf.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (continuous_abs.measurable.comp mf) measurable_const)).mpr
    exact hπ.mono fun x hx => hθ.mono fun y hy => (abs_add_le x (s*y)).trans (add_le_add hx (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg s)))
  have mix : (U : Measure ℝ) = ∑ i : I, w i • (V i : Measure ℝ) :=
    weighted_row_convolution π θ hs R hπ j
  have h := mul_le_mul_of_nonneg_right (bits_increment_mixture w V supV U supU mix j m)
    (Real.log_pos one_lt_two).le
  have low (i : I) : dyadicBits (Y i) j * Real.log 2 ≤ C := row_coarse_entropy π θ hs j i.val hstop hA hθ
  have total : (∑ i, (w i).toReal) = 1 := sum_real_weights w
  have loss : (∑ i, (w i).toReal*(dyadicBits (Y i) j*Real.log 2)) ≤ C := calc
    _ ≤ ∑ i, (w i).toReal*C := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (low i) ENNReal.toReal_nonneg
    _ = _ := by rw [← sum_mul,total,one_mul]
  change (∑ i, (w i).toReal * (dyadicBits (Y i) (j+m)-dyadicBits (Y i) j))*Real.log 2 ≤
    (dyadicBits out (j+m)-dyadicBits out j)*Real.log 2 at h
  rw [sum_mul] at h
  simp_rw [mul_sub,sub_mul,mul_assoc] at h
  rw [sum_sub_distrib] at h
  change (∑ i, (w i).toReal*(dyadicBits (Y i) (j+m)*Real.log 2)) ≤ _+C
  linarith

end
end BanajiYu.Components

#print axioms BanajiYu.Components.conv_bits_baseline
#print axioms BanajiYu.Components.bits_increment_mixture
#print axioms BanajiYu.Components.stopped_increment
