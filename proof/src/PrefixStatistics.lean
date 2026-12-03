import PrefixRowEntropy

/-! Every real statistic of the stopped prefix law depends on a finite rule
word. This makes the entropy and the high-row mass measurable and integrable. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

def wordPrefix (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {k : ℕ} (v : Fin k → R) : PMF ℝ :=
  (wordLaw (fun i => p (v i))).map (fun t => ∑ i : Fin k, b^(i:ℕ)*d (v i) (t i))

def rulePrefix (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (k : ℕ) (ω : ℕ → R) : PMF ℝ :=
  wordPrefix b d p (fun i : Fin k => ω i.val)

omit [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)] in
theorem prefix_statistic_integrable (μ : Measure (ℕ → R)) [IsFiniteMeasure μ]
    (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (k : ℕ) (f : PMF ℝ → ℝ) :
    Integrable (fun ω => f (rulePrefix b d p k ω)) μ := by
  let F := fun v : Fin k → R => f (wordPrefix b d p v)
  let V := fun (ω : ℕ → R) (i : Fin k) => ω i.val
  have mv : Measurable V := Measurable.of_eval fun i => measurable_pi_apply i.val
  obtain ⟨C,hC⟩ := (Set.finite_range (fun v => ‖F v‖)).bddAbove
  exact Integrable.of_bound ((measurable_of_finite F).comp mv).aestronglyMeasurable C
    (Eventually.of_forall fun ω => hC ⟨V ω,rfl⟩)

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem rule_prefix_support (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (k : ℕ) (ω : ℕ → R) : ∀ᵐ x ∂(rulePrefix b d p k ω).toMeasure, |x| ≤ rad := by
  let D := fun j : ℕ => A (ω j)
  let X := fun w : (j : ℕ) → D j => ∑ i ∈ range k, b^i*d (ω i) (w i)
  have mx : Measurable X := (range k).measurable_fun_sum fun i _ => measurable_const.mul
    ((measurable_of_finite _).comp (measurable_pi_apply i))
  change ∀ᵐ x ∂(prefixLaw b (fun j => d (ω j)) (fun j => p (ω j)) k).toMeasure, |x| ≤ rad
  rw [← prefix_measure,ae_map_iff mx.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
  exact Eventually.of_forall fun w => (DyadicEntropy.scalar_tail_bounds hb.le hlt hM
    (fun j => d (ω j) (w j)) (fun j => hd ..) k).2.1.trans hr

def prefixHigh (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    (s rad ε : ℝ) (k j m : ℕ) (ω : ℕ → R) : ℝ := by
  classical
  let π := (rulePrefix b d p k ω).toMeasure
  exact ∑ i : cells rad j, if ε < dyadicBits (rowInput π s j i.val) m/m then π.real (cellSet j i.val) else 0

omit [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)] in
theorem prefix_high_integrable (μ : Measure (ℕ → R)) [IsFiniteMeasure μ]
    (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (s rad ε : ℝ) (k j m : ℕ) :
    Integrable (prefixHigh b d p s rad ε k j m) μ := by
  classical
  exact prefix_statistic_integrable μ b d p k (fun q => ∑ i : cells rad j,
    if ε < dyadicBits (rowInput q.toMeasure s j i.val) m/m then q.toMeasure.real (cellSet j i.val) else 0)

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem prefix_high_bounds (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (s ε : ℝ) (k j m : ℕ) (ω : ℕ → R) :
    0 ≤ prefixHigh b d p s rad ε k j m ω ∧ prefixHigh b d p s rad ε k j m ω ≤ 1 := by
  let π := (rulePrefix b d p k ω).toMeasure
  have hp := rule_prefix_support d p hb hlt hM hr hd k ω
  let w := coarseWeights π rad hp j
  unfold prefixHigh
  constructor
  · exact sum_nonneg fun i _ => by split_ifs <;> first | exact le_rfl | exact measureReal_nonneg
  · refine (sum_le_sum (g := fun i => (w i).toReal) (fun i _ => ?_)).trans_eq (sum_real_weights w)
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg

end
end BanajiYu.Components

#print axioms BanajiYu.Components.prefix_statistic_integrable
#print axioms BanajiYu.Components.rule_prefix_support
#print axioms BanajiYu.Components.prefix_high_integrable
#print axioms BanajiYu.Components.prefix_high_bounds
