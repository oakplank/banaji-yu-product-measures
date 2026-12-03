import OriginalCoupledRows
import OriginalAffineSeries
import ThinGeometry

/-! Integrating the conditional input law over the fresh raw histories
gives the original invariant probability. Every realized address stays
in the original affine hull. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix Thin
open scoped ENNReal BigOperators Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : System ι) (q n : ℕ)

def input (r : ℕ → Rule ι n) (a : Randomness S q n) := value (pairedSystem S n) (realizedWords S q n (r,a))
def conditional (r : ℕ → Rule ι n) := (randomLaw S q n).map (input S q n r)

theorem measurable_input : Measurable (fun z : (ℕ → Rule ι n) × Randomness S q n => input S q n z.1 z.2) := by
  classical
  apply (measurable_value (pairedSystem S n)).comp
  apply Measurable.of_eval
  intro j
  apply (measurable_of_finite (draw S q n)).comp
  exact ((measurable_pi_apply j).comp measurable_fst).prodMk
    (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))

set_option maxHeartbeats 800000 in
theorem measurable_input_at (r : ℕ → Rule ι n) : Measurable (input S q n r) := by
  classical
  unfold input
  apply (measurable_value (pairedSystem S n)).comp
  apply Measurable.of_eval
  intro j
  apply (measurable_of_finite (draw S q n)).comp
  exact measurable_const.prodMk (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))

instance (r : ℕ → Rule ι n) : IsProbabilityMeasure (conditional S q n r) :=
  ⟨by rw [conditional,Measure.map_apply (measurable_input_at S q n r) MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem measurable_conditional {E : Set ℝ} (mE : MeasurableSet E) : Measurable (fun r => conditional S q n r E) := by
  simp only [conditional,Measure.map_apply (measurable_input_at S q n _) mE]
  exact measurable_measure_prodMk_left ((measurable_input S q n) mE)

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem paired_quarter (G : SwapGeometry S n) (z : WordPair ι n) : |((pairedSystem S n).map z).scale| ≤ 1/4 :=
  G.quarter ⟨z.1,z.2⟩

theorem input_mix (G : SwapGeometry S n) (p : PMF ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (stat : μ=∑ a,p a • μ.map (S.map a).eval) {E : Set ℝ} (mE : MeasurableSet E) :
    (∫⁻ r,conditional S q n r E ∂digitMeasure (fun _ : ℕ => rawRuleLaw p n))=μ E := by
  have code : MeasurePreserving (value (pairedSystem S n)) (digitMeasure (fun _ : ℕ => originalPairs n p)) μ :=
    ⟨measurable_value _,original_series_law _ _ _ (paired_stationary S n p μ stat) (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num) (paired_quarter S n G)⟩
  have eqn := congrArg (fun ν : Measure ℝ => ν E) (code.comp (original_coupled_stream S q n p)).map_eq
  change (((digitMeasure (fun _ : ℕ => rawRuleLaw p n)).prod (randomLaw S q n)).map
    (fun z => input S q n z.1 z.2)) E=μ E at eqn
  rw [Measure.map_apply (measurable_input S q n) mE,Measure.prod_apply ((measurable_input S q n) mE)] at eqn
  change (∫⁻ r,(randomLaw S q n) (input S q n r ⁻¹' E) ∂digitMeasure (fun _ : ℕ => rawRuleLaw p n))=μ E at eqn
  simpa only [conditional,Measure.map_apply (measurable_input_at S q n _) mE] using eqn

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem input_mem (G : SwapGeometry S n) (r : ℕ → Rule ι n) (u : Randomness S q n) : input S q n r u ∈ Icc S.lo S.hi := by
  let P := pairedSystem S n
  let w := realizedWords S q n (r,u)
  have lim := word_limit P (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (paired_quarter S n G) w S.lo
  exact isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall (fun i => composition_mem P _ ⟨le_rfl,S.hull⟩))

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.input_mix
#print axioms BanajiYu.Signed.Coding.input_mem
