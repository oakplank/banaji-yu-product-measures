import ActiveFactors
import LogLinearization
import Mathlib.MeasureTheory.Function.Jacobian

/-! Positive logarithmic null tests suffice for the exact original product law. -/
namespace BanajiYu.Signed.Bands
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I]

theorem measurable_sumLog : Measurable (sumLog : (I → ℝ) → ℝ) := by unfold sumLog; fun_prop

def positiveLogTest (E : Set ℝ) := {x : I → ℝ | (∀ i,0<x i) ∧ sumLog x∈E}

theorem measurable_positiveLogTest {E : Set ℝ} (mE : MeasurableSet E) :
    MeasurableSet (positiveLogTest (I := I) E) := by
  apply MeasurableSet.inter _ (measurable_sumLog mE)
  change MeasurableSet {x : I → ℝ | ∀ i,0<x i}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

theorem original_product_of_log_null {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (pos : ∀ i,(μ i).support⊆Ioi 0)
    (null : ∀ E,MeasurableSet E → volume E=0 → Measure.pi μ (positiveLogTest E)=0) :
    productLaw μ≪volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro B mB hB
  let E := Real.exp ⁻¹' B
  have zero : volume E=0 := by
    have image := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (f := Real.log) volume
      (s := B∩Ioi (0:ℝ)) (fun x hx => (Real.differentiableAt_log hx.2.ne').differentiableWithinAt)
      (measure_mono_null Set.inter_subset_left hB)
    exact measure_mono_null (t := Real.log '' (B∩Ioi (0:ℝ))) (fun x hx => ⟨Real.exp x,⟨hx,Real.exp_pos _⟩,Real.log_exp _⟩) image
  have full : ∀ᵐ x ∂Measure.pi μ,∀ i,0<x i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval μ i).quasiMeasurePreserving.ae (Filter.Eventually.mono (p := fun x => x∈(μ i).support) (μ i).support_mem_ae (fun _ hx => pos i hx))
  rw [productLaw,Measure.map_apply (by fun_prop) mB]
  apply le_antisymm _ bot_le
  apply (measure_mono_ae (t := positiveLogTest E) _).trans (null E (Real.measurable_exp mB) zero).le
  filter_upwards [full] with x hx hin
  refine ⟨hx,?_⟩
  change Real.exp (∑ i,Real.log (x i))∈B
  change (∏ i,x i)∈B at hin
  simpa only [Real.exp_sum,Real.exp_log (hx _)] using hin

theorem correlation_dimension_le_one (μ : Measure ℝ) : lowerCorrelationDimension μ≤1 := by
  unfold lowerCorrelationDimension
  generalize h : ({s : ℝ | _} : Set ℝ)=S
  by_cases nonempty : S.Nonempty
  · apply csSup_le nonempty
    intro x hx
    rw [← h] at hx
    exact hx.2.1.le
  · rw [Set.not_nonempty_iff_eq_empty.mp nonempty,Real.sSup_empty]
    norm_num

theorem positive_null_of_local_ac (μ : Measure (I → ℝ)) {E : Set ℝ} (mE : MeasurableSet E) (null : volume E=0)
    (localAC : ∀ᵐ x ∂μ,(∀ i,0<x i) → ∃ U : Set (I → ℝ),IsOpen U ∧ x∈U ∧ (μ.restrict U).map sumLog≪volume) :
    μ (positiveLogTest E)=0 := by
  let A := positiveLogTest (I := I) E
  let ν := μ.restrict A
  have mA := measurable_positiveLogTest (I := I) mE
  have full : ∀ᵐ x ∂ν,x∈A := ae_restrict_mem mA
  have impossible : ∀ᵐ _ ∂ν,False := by
    filter_upwards [ν.support_mem_ae,full,ae_mono Measure.restrict_le_self localAC] with x xs xa hx
    obtain ⟨U,op,inc,ac⟩ := hx xa.1
    have z := ac null
    rw [Measure.map_apply measurable_sumLog mE,Measure.restrict_apply (measurable_sumLog mE)] at z
    have v : ν U=0 := by
      rw [show ν=μ.restrict A from rfl,Measure.restrict_apply op.measurableSet]
      exact measure_mono_null (t := (sumLog ⁻¹' E)∩U) (fun y hy => ⟨hy.2.2,hy.1⟩) z
    exact (Measure.mem_support_iff_forall x |>.mp xs U (op.mem_nhds inc)).ne' v
  have zero : ν Set.univ=0 := by simpa only [ae_iff,Set.ofPred_true,not_false_eq_true] using impossible
  simpa only [ν,Measure.restrict_apply_univ] using zero

end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.correlation_dimension_le_one
#print axioms BanajiYu.Signed.Bands.original_product_of_log_null
#print axioms BanajiYu.Signed.Bands.positive_null_of_local_ac
