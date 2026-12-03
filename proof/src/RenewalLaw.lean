import GroupedPrefixes
import Mathlib.Probability.StrongLaw

/-! Almost-sure version for the original block observations at renewals.
The current rule can be length-biased. Rules drawn after it are fresh.
No independence of the stride selection process is assumed. -/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory

namespace BanajiYu.Prefix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Conditions used by the strong law after the initial, possibly biased block. -/
structure FreshTail (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop where
  integrable : Integrable (X 1) μ
  indep : ∀ ⦃i j : ℕ⦄, i ≠ j → IndepFun (X (i + 1)) (X (j + 1)) μ
  ident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) μ μ

/-- Any real-valued observation of a finite fresh rule has these properties. -/
theorem freshTail_of_rules [IsProbabilityMeasure μ] {R : Type*} [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (rule : ℕ → Ω → R) (f : R → ℝ)
    (hindep : ∀ ⦃i j : ℕ⦄, i ≠ j → IndepFun (rule (i + 1)) (rule (j + 1)) μ)
    (hident : ∀ i : ℕ, IdentDistrib (rule (i + 1)) (rule 1) μ μ) :
    FreshTail μ (fun j ω => f (rule j ω)) := by
  have hf : Measurable f := measurable_of_finite f
  constructor
  · refine Integrable.of_bound (hf.comp_aemeasurable (hident 0).aemeasurable_snd).aestronglyMeasurable
      (∑ s, ‖f s‖) (Eventually.of_forall fun ω => ?_)
    exact single_le_sum (fun s _ => norm_nonneg (f s)) (mem_univ (rule 1 ω))
  · exact fun _ _ h => (hindep h).comp hf hf
  · exact fun i => (hident i).comp hf

theorem FreshTail.ae_mean {X : ℕ → Ω → ℝ} (h : FreshTail μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => cumulative (fun j => X j ω) n / n)
      atTop (𝓝 (∫ ω, X 1 ω ∂μ)) := by
  have hs := strong_law_ae_real (μ := μ) (fun i => X (i + 1)) h.integrable
    (fun _ _ hne => h.indep hne) h.ident
  filter_upwards [hs] with ω hω
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hz := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => X 0 ω / n) 1).mpr
    (tendsto_const_div_atTop_nhds_zero_nat _)
  have hsum := (hω.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).add hz
  simp only [mul_one, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (∑ i ∈ range n, X (i + 1) ω) / n * ((n : ℝ) / (n + 1)) +
    X 0 ω / (↑(n + 1) : ℝ) = cumulative (fun j => X j ω) (n + 1) / ↑(n + 1)
  rw [cumulative, sum_range_succ', Nat.cast_add, Nat.cast_one]
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Fine-entropy limit with the means evaluated under the block law. The legal
alphabet, ages, cuts and signed translations may all depend on the environment.
The random geometric assumption is an eventual gap for the projected words. -/
theorem ae_grouped_fine_entropy_limit [IsProbabilityMeasure μ]
    {k : ℕ} {A : Ω → Fin k → ℕ → Type*} [∀ ω i r, Fintype (A ω i r)]
    {diam T D : ℝ} (hd : 1 ≤ diam) (hT : 0 < T) (q : ℕ) (hq : D / T < ((q + 1 : ℕ) : ℝ))
    (e : Fin k → ℝ) (age : Ω → Fin k → ℝ) (c : Ω → Fin k → ℕ → ℕ)
    (dur : Fin k → ℕ → Ω → ℝ) (cap : ℝ)
    (p : (ω : Ω) → (i : Fin k) → (r : ℕ) → PMF (A ω i r))
    (tr : (ω : Ω) → (i : Fin k) → (r : ℕ) → A ω i r → ℝ)
    (hpos : ∀ i r ω, 0 < dur i r ω) (hcap : ∀ i r ω, dur i r ω ≤ cap)
    (hzero : ∀ ω i, c ω i 0 = 0) (hmono : ∀ ω i, Monotone (c ω i))
    (cut : ∀ ω i (m : ℕ), cumulative (fun r => dur i r ω) (c ω i m) ≤ ↑m * T + age ω i ∧
      ↑m * T + age ω i < cumulative (fun r => dur i r ω) (c ω i m + 1))
    (times : ∀ i, FreshTail μ (dur i))
    (rewards : ∀ i, FreshTail μ (fun r ω => nats (p ω i r)))
    (gap : ∀ᵐ ω ∂μ, ExponentialGap T D
      (strideDigit (c ω) T e (age ω) (fun i r => dur i r ω) (tr ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => fineBits diam T q
      (strideDigit (c ω) T e (age ω) (fun i r => dur i r ω) (tr ω))
      (strideLaw (c ω) (p ω)) n / n) atTop
      (𝓝 (∑ i, (∫ ω, nats (p ω i 1) ∂μ) / (∫ ω, dur i 1 ω ∂μ))) := by
  have hL (i : Fin k) : 0 < ∫ ω, dur i 1 ω ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos i 1 ω).le) (times i).integrable]
    have hs : Function.support (dur i 1) = Set.univ :=
      Set.eq_univ_of_forall (fun ω => (hpos i 1 ω).ne')
    simp [hs]
  filter_upwards [ae_all_iff.mpr (fun i => (times i).ae_mean),
    ae_all_iff.mpr (fun i => (rewards i).ae_mean), gap] with ω ht hj hg
  exact grouped_fine_entropy_limit (c ω) hd hT q hq e (age ω) _ _ _ cap (p ω) (tr ω)
    hL (fun i r => hpos i r ω) (fun i r => hcap i r ω) (hzero ω) (hmono ω) (cut ω) ht hj hg

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.freshTail_of_rules
#print axioms BanajiYu.Prefix.FreshTail.ae_mean
#print axioms BanajiYu.Prefix.ae_grouped_fine_entropy_limit
