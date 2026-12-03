import Conjecture46Proof

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

#print BanajiYu.Similarities
#print BanajiYu.SelfSimilarLaw
#print BanajiYu.lowerCorrelationDimension
#print BanajiYu.productLaw
#print BanajiYu.Conjecture46

/-- Check the theorem with the input laws, dimension and product expanded. -/
example : ∀ (n : ℕ) (μ : Fin n → Measure ℝ),
  (∀ i, IsProbabilityMeasure (μ i) ∧
    ∃ (S : BanajiYu.Similarities) (w : Fin S.count → ℝ≥0),
    (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
    μ i = ∑ j, (w j : ℝ≥0∞) • (μ i).map (fun x => S.slope j * x + S.offset j)) →
  (∀ i, (μ i).support ⊆ Ioi (0 : ℝ)) →
  1 < ∑ i, sSup {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ C > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
    (∫ ξ in Metric.ball (0 : ℝ) R, ‖charFun (μ i) (-(2 * Real.pi) * ξ)‖ ^ 2) ≤ C * R ^ (1-s)} →
  (Measure.pi μ).map (fun x : Fin n → ℝ => ∏ i, x i) ≪ (volume : Measure ℝ) :=
  BanajiYu.conjecture46_proved

#print axioms BanajiYu.conjecture46_proved
