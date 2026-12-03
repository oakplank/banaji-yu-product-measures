import OriginalInputLaw
import RealFreshPaths
import Mathlib.Probability.Independence.Integration

/-! Integrating over the full fresh raw histories gives the original product
of input measures. After fixing a raw history, the coordinate inputs are
still sampled with independent private choices. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix RealClock Thin
open scoped ENNReal BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin k → RealClock.Coordinate n)

abbrev inputProducts (r : Streams C) := Measure.pi (fun i => conditional (C i).sys (C i).q n (r i))
theorem measurable_inputKernel : Measurable (inputProducts C) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨u,mu,rfl⟩
  simp only [inputProducts,Measure.pi_pi]
  exact Finset.measurable_fun_prod _ (fun i _ =>
    (measurable_conditional (C i).sys (C i).q n (mu i (Set.mem_univ i))).comp (measurable_pi_apply i))

theorem measurable_inputProducts {E : Set (Fin k → ℝ)} (mE : MeasurableSet E) :
    Measurable (fun r => inputProducts C r E) := (Measure.measurable_coe mE).comp (measurable_inputKernel C)

theorem fresh_product_integral (p : RealClock.Weights C) (μ : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (G : ∀ i,SwapGeometry (C i).sys n) (stat : ∀ i,μ i=∑ a,p i a • (μ i).map ((C i).sys.map a).eval)
    {E : Set (Fin k → ℝ)} (mE : MeasurableSet E) :
    (∫⁻ r,inputProducts C r E ∂freshStreams C p)=Measure.pi μ E := by
  let W := freshStreams C p
  let L := W.bind (inputProducts C)
  have mix (A : Set (Fin k → ℝ)) (mA : MeasurableSet A) : L A=∫⁻ r,inputProducts C r A ∂W :=
    Measure.bind_apply mA (measurable_inputKernel C).aemeasurable
  have law : Measure.pi μ=L := by
    apply Measure.pi_eq
    intro sets ms
    rw [mix _ (MeasurableSet.univ_pi ms)]
    let f := fun i r => conditional (C i).sys (C i).q n r (sets i)
    have mf (i : Fin k) : Measurable (f i) := measurable_conditional (C i).sys (C i).q n (ms i)
    have ind : iIndepFun (fun i (r : Streams C) => f i (r i)) W := by
      change iIndepFun _ (Measure.pi _)
      rw [← Measure.infinitePi_eq_pi]
      exact iIndepFun_infinitePi (fun i => mf i)
    simp only [inputProducts,Measure.pi_pi]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ ind (fun i => (mf i).comp (measurable_pi_apply i))]
    apply prod_congr rfl
    intro i _
    have ev := (measurePreserving_eval (fun i => digitMeasure (fun _ : ℕ => rawRuleLaw (p i) n)) i).map_eq
    have int : (∫⁻ r,f i (r i) ∂W)=∫⁻ r,f i r ∂digitMeasure (fun _ : ℕ => rawRuleLaw (p i) n) := by
      rw [← ev,lintegral_map (mf i) (measurable_pi_apply i)]
      rfl
    exact int.trans (input_mix (C i).sys (C i).q n (G i) (p i) (μ i) (stat i) (ms i))
  rw [law,mix E mE]

theorem stationary_null_lift (p : RealClock.Weights C) (μ : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (G : ∀ i,SwapGeometry (C i).sys n) (stat : ∀ i,μ i=∑ a,p i a • (μ i).map ((C i).sys.map a).eval)
    {Y : Type*} [MeasurableSpace Y] (σ : Measure Y) (Q : Kernel Y (RealClock.Paths C)) [IsMarkovKernel Q]
    (mix : Q ∘ₘ σ=stationaryPaths C p) {E : Set (Fin k → ℝ)} (mE : MeasurableSet E)
    (zero : ∀ᵐ y ∂σ,∀ᵐ w ∂Q y,inputProducts C (pathStreams C w) E=0) : Measure.pi μ E=0 := by
  let B := {r : Streams C | inputProducts C r E=0}
  have mB : MeasurableSet B := measurableSet_eq_fun (measurable_inputProducts C mE) measurable_const
  have full : ∀ᵐ w ∂stationaryPaths C p,pathStreams C w ∈ B := by
    rw [← mix]
    exact Measure.ae_comp_of_ae_ae ((measurable_pathStreams C) mB) zero
  have image : ∀ᵐ r ∂(stationaryPaths C p).map (pathStreams C),r∈B :=
    (ae_map_iff (measurable_pathStreams C).aemeasurable mB).mpr full
  rw [← fresh_product_integral C p μ G stat mE]
  exact lintegral_eq_zero_of_ae_eq_zero ((fresh_streams_ac C p).ae_le image)

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.measurable_inputProducts
#print axioms BanajiYu.Signed.Coding.fresh_product_integral
#print axioms BanajiYu.Signed.Coding.stationary_null_lift
