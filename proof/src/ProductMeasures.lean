import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-!
Banaji and Yu, Conjectures 4.5 and 4.6. The two propositions below state
the targets. The theorems following them establish implications and cases.
All sets, measures, dimensions and products use their actual mathematical definitions.
-/

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace BanajiYu

/-- A finite family of contracting similarities of the real line. The slope has
either sign. The original paper excludes families with a common fixed point. -/
structure Similarities where
  count : ℕ
  slope : Fin count → ℝ
  offset : Fin count → ℝ
  contracting : ∀ i, 0 < |slope i| ∧ |slope i| < 1
  noCommonFixedPoint : ¬ ∃ x : ℝ, ∀ i, slope i*x + offset i = x

def Similarities.act (S : Similarities) (i : Fin S.count) (x : ℝ) : ℝ :=
  S.slope i*x + S.offset i

def SelfSimilarSet (A : Set ℝ) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ ∃ S : Similarities, A = ⋃ i, S.act i '' A

def SelfSimilarLaw (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ (S : Similarities) (w : Fin S.count → ℝ≥0),
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    μ = ∑ i, (w i : ℝ≥0∞) • μ.map (S.act i)

/-- Equation (2.1) in Banaji–Yu with p = 2 in ambient dimension one.
Mathlib uses exp(itx), so -2πξ is the frequency for the paper's convention.
-/
noncomputable def lowerCorrelationDimension (μ : Measure ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ C > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
    (∫ ξ in Metric.ball (0 : ℝ) R, ‖charFun μ (-(2*Real.pi)*ξ)‖ ^ 2) ≤ C*R^(1-s)}

def arithmeticProduct {n : ℕ} (A : Fin n → Set ℝ) : Set ℝ :=
  (fun x : Fin n → ℝ => ∏ i, x i) '' (univ.pi A)

noncomputable def productLaw {n : ℕ} (μ : Fin n → Measure ℝ) : Measure ℝ :=
  (Measure.pi μ).map (fun x : Fin n → ℝ => ∏ i, x i)

/-- Published set conjecture. -/
def Conjecture45 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Set ℝ), (∀ i, SelfSimilarSet (A i)) →
    1 < ∑ i, dimH (A i) → 0 < volume (arithmeticProduct A)

/-- Published measure conjecture. Positive support is a pointwise condition on the
topological support. The probability on the input product is independent. -/
def Conjecture46 : Prop :=
  ∀ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, SelfSimilarLaw (μ i)) →
    (∀ i, (μ i).support ⊆ Ioi 0) → 1 < ∑ i, lowerCorrelationDimension (μ i) →
    productLaw μ ≪ volume

/-- Any number of independent real factors: a single absolutely continuous coordinate
suffices as long as the other coordinates almost surely avoid zero. -/
theorem productLaw_ac_of_factor {n : ℕ} (μ : Fin (n+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (j : Fin (n+1)) (hj : μ j ≪ volume)
    (hnz : ∀ i, i ≠ j → ∀ᵐ t ∂μ i, t ≠ 0) : productLaw μ ≪ volume := by
  let ν := Measure.pi fun i : Fin n => μ (j.succAbove i)
  let f : ℝ × (Fin n → ℝ) → ℝ := fun p => p.1 * ∏ i, p.2 i
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hsplit := measurePreserving_piFinSuccAbove (α := fun _ => ℝ) μ j
  have heq : ((μ j).prod ν).map f = productLaw μ := by
    change ((μ j).prod (Measure.pi fun i => μ (j.succAbove i))).map f = _
    rw [← hsplit.map_eq, Measure.map_map hf hsplit.measurable]
    congr 1
    funext x
    exact (Fin.prod_univ_succAbove x j).symm
  rw [← heq]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hnull
  have hall : ∀ᵐ y ∂ν, ∀ i, y i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun k => μ (j.succAbove k)) i).quasiMeasurePreserving.ae
      (hnz _ (Fin.succAbove_ne j i))
  rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs)]
  calc
    _ = ∫⁻ _, (0 : ℝ≥0∞) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hall] with y hy
      change μ j ((· * ∏ i, y i) ⁻¹' s) = 0
      apply hj
      rw [Real.volume_preimage_mul_right (Finset.prod_ne_zero_iff.mpr fun i _ => hy i), hnull,
        mul_zero]
    _ = 0 := by simp

/-- A density for a probability carried by a compact product forces positive length
of the entire arithmetic product. Each factor can have overlaps or contain zero. -/
theorem arithmeticProduct_positive_of_ac {n : ℕ} (A : Fin n → Set ℝ)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hc : ∀ i, IsCompact (A i)) (hone : ∀ i, μ i (A i) = 1)
    (hac : productLaw μ ≪ volume) : 0 < volume (arithmeticProduct A) := by
  have hf : Continuous (fun x : Fin n → ℝ => ∏ i, x i) := by fun_prop
  have hm : MeasurableSet (arithmeticProduct A) :=
    ((isCompact_univ_pi hc).image hf).isClosed.measurableSet
  apply pos_iff_ne_zero.mpr
  intro hz
  have h := hac hz
  rw [productLaw, Measure.map_apply hf.measurable hm] at h
  have hle : Measure.pi μ (univ.pi A) = 0 := measure_mono_null
    (fun x hx => show (∏ i, x i) ∈ arithmeticProduct A from ⟨x, hx, rfl⟩) h
  simp [Measure.pi_pi, hone] at hle

/-- The one-coordinate approximation needed in the set proof. A scaled positive
subsystem is carried by the original set and loses arbitrarily little dimension.
This assertion involves no arithmetic products. The real scalar allows reflection. -/
def SubsystemApproximation : Prop :=
  ∀ A : Set ℝ, SelfSimilarSet A → ∀ ε : ℝ, 0 < ε →
    ∃ (μ : Measure ℝ) (c : ℝ), SelfSimilarLaw μ ∧ μ.support ⊆ Ioi 0 ∧
      c ≠ 0 ∧ μ ((c * ·) ⁻¹' A) = 1 ∧
      (dimH A).toReal - ε < lowerCorrelationDimension μ

/-- The complete passage from probability densities on positive subsystems to the
set conjecture on all of ℝ. Both inputs are explicit hypotheses. -/
theorem set_conjecture_of_measure_conjecture (approx : SubsystemApproximation)
    (ac : Conjecture46) : Conjecture45 := by
  classical
  intro n A hA hdim
  let D : ℝ := ∑ i, (dimH (A i)).toReal
  have finiteSum : (∑ i, dimH (A i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => Real.dimH_ne_top (A i)
  have hD : 1 < D := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top finiteSum).2 hdim
    simpa [D, ENNReal.toReal_sum (fun i _ => Real.dimH_ne_top (A i))] using h
  let ε := (D-1)/((n:ℝ)+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hD) (by positivity)
  choose μ c hμ hpos hc hmass hκ using fun i => approx (A i) (hA i) ε hε
  let inst (i : Fin n) : IsProbabilityMeasure (μ i) := (hμ i).1
  have hκsum : 1 < ∑ i, lowerCorrelationDimension (μ i) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => (hκ i).le)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    change D - n*ε ≤ _ at hsum
    have heq : ε*((n:ℝ)+1) = D-1 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let B (i : Fin n) := (c i * ·) ⁻¹' A i
  have hcompact (i : Fin n) : IsCompact (B i) :=
    (Homeomorph.mulLeft₀ (c i) (hc i)).isCompact_preimage.mpr (hA i).2.1
  have hlen := arithmeticProduct_positive_of_ac B μ hcompact hmass (ac n μ hμ hpos hκsum)
  have hsub : arithmeticProduct B ⊆ ((∏ i, c i) * ·) ⁻¹' arithmeticProduct A := by
    rintro t ⟨x, hx, rfl⟩
    exact ⟨fun i => c i*x i, fun i _ => hx i (Set.mem_univ i), Finset.prod_mul_distrib⟩
  apply pos_iff_ne_zero.mpr
  intro hz
  have hnull : volume (((∏ i, c i) * ·) ⁻¹' arithmeticProduct A) = 0 := by
    rw [Real.volume_preimage_mul_left (Finset.prod_ne_zero_iff.mpr fun i _ => hc i), hz, mul_zero]
  exact hlen.ne' (measure_mono_null hsub hnull)

/-- Multiplication by a zero coordinate really can destroy absolute continuity. -/
theorem zero_atom_not_ac : ¬ (Measure.dirac (0 : ℝ) ≪ volume) := by
  intro h
  have hz := h (show volume ({0} : Set ℝ) = 0 by simp)
  simp at hz

#print axioms productLaw_ac_of_factor
#print axioms arithmeticProduct_positive_of_ac
#print axioms set_conjecture_of_measure_conjecture
#print axioms zero_atom_not_ac

end BanajiYu
