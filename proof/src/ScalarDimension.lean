import FineEntropyLimit

/-! The geometric upper bound on coarse entropy does not require a gap.
After the fine-entropy calculation, the scalar dimension deduction has two
analytic inputs: coarse entropy dimension and the inverse entropy estimate. -/

open Filter Finset MeasureTheory
open scoped ENNReal BigOperators Topology

namespace BanajiYu.Prefix
noncomputable section

/-- Merging cells of a finite probability law can only lower Shannon entropy. -/
theorem nats_map_le {α β : Type*} [Fintype α] (p : PMF α) (f : α → β) :
    nats (p.map f) ≤ nats p := by
  classical
  let bins := univ.image f
  let mass (b : β) := ((p.map f) b).toReal
  let info (b : β) := -Real.log (mass b)
  have hmass (b : β) : mass b = ∑ a, if f a = b then (p a).toReal else 0 := by
    simp only [mass, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun a _ => by split <;> simp [p.apply_ne_top a])]
    apply sum_congr rfl
    intro a _
    by_cases h : f a = b <;> simp [h, Ne.symm]
  have off (b : β) (hb : b ∉ bins) : summand ((p.map f) b) = 0 := by
    have hne (a : α) : f a ≠ b := fun h => hb (mem_image.mpr ⟨a, mem_univ _, h⟩)
    change mass b * info b = 0
    simp [hmass, hne]
  have perBin (b : β) : summand ((p.map f) b) =
      ∑ a, if f a = b then (p a).toReal * info b else 0 := by
    change mass b * info b = _
    rw [hmass, sum_mul]
    exact sum_congr rfl fun a _ => by split <;> simp_all
  calc
    nats (p.map f) = ∑ b ∈ bins, summand ((p.map f) b) := tsum_eq_sum off
    _ = ∑ a, (p a).toReal * info (f a) := by
      simp_rw [perBin]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      simp [bins]
    _ ≤ ∑ a, summand (p a) := by
      apply sum_le_sum
      intro a _
      have hle : (p a).toReal ≤ mass (f a) := by
        rw [hmass]
        exact (by simpa using (single_le_sum (s := univ)
          (f := fun w => if f w = f a then (p w).toReal else 0)
          (fun w _ => by split <;> positivity) (mem_univ a)))
      by_cases h : (p a).toReal = 0
      · simp [summand, h]
      · have hp : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
        exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hp hle)) hp.le
    _ = _ := (tsum_fintype _).symm

theorem coarse_le_word_entropy {A : ℕ → Type*} [∀ r, Fintype (A r)]
    (b : ℝ) (digit : (j : ℕ) → A j → ℝ) (p : (j : ℕ) → PMF (A j)) (m n : ℕ) :
    dyadicBits (prefixLaw b digit p m).toMeasure n ≤
      (∑ j ∈ range m, nats (p j)) / Real.log 2 := by
  rw [dyadicBits_eq_cellLaw, prefixLaw, PMF.map_comp]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact (nats_map_le _ _).trans_eq ((nats_wordLaw _).trans
    (Fin.sum_univ_eq_sum_range (fun j => nats (p j)) m))

/-- Both coarse and fine in the inverse estimate are the actual projected prefix
measures. Fine convergence and the upper bound on α are proved from the digits. -/
theorem scalar_dimension_of_coarse_and_inverse {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → ℕ → Type*} [∀ ω j, Fintype (A ω j)]
    {diam T D J α : ℝ} (hd : 1 ≤ diam) (hT : 0 < T) (hα : α ≤ 1)
    (q : ℕ) (hq : D / T < ((q + 1 : ℕ) : ℝ))
    (digit : (ω : Ω) → (j : ℕ) → A ω j → ℝ) (p : (ω : Ω) → (j : ℕ) → PMF (A ω j))
    (gap : ∀ᵐ ω ∂μ, ExponentialGap T D (digit ω))
    (mean : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => (∑ j ∈ range m, nats (p ω j)) / m) atTop (𝓝 J))
    (coarse : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      fineBits diam T 0 (digit ω) (p ω) n / n) atTop (𝓝 α))
    (inverse : α < 1 → TendstoInMeasure μ (fun n ω =>
      fineBits diam T q (digit ω) (p ω) n / n - fineBits diam T 0 (digit ω) (p ω) n / n)
      atTop (fun _ => 0)) :
    α = min 1 (J / T) := by
  have hf : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      fineBits diam T q (digit ω) (p ω) n / n) atTop (𝓝 (J / T)) := by
    filter_upwards [gap, mean] with ω hg hm
    exact fine_entropy_limit hd hT q hq _ _ hg hm
  have upper : α ≤ J / T := by
    obtain ⟨ω, hg, hc, hfω⟩ := (gap.and (coarse.and hf)).exists
    apply le_of_tendsto_of_tendsto hc hfω
    filter_upwards [eventually_fine_entropy hd hT q hq _ (p ω) hg] with n hn
    rw [hn]
    apply div_le_div_of_nonneg_right _ n.cast_nonneg
    simpa only [fineBits, zero_add, one_mul] using
      coarse_le_word_entropy (Real.exp (-T)) (digit ω) (p ω) (depth diam T n) n
  exact ConstantStride.dimension_of_entropy_limits (μ := μ)
    (fun n ω => fineBits diam T 0 (digit ω) (p ω) n / n)
    (fun n ω => fineBits diam T q (digit ω) (p ω) n / n) hα upper coarse hf inverse

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.nats_map_le
#print axioms BanajiYu.Prefix.coarse_le_word_entropy
#print axioms BanajiYu.Prefix.scalar_dimension_of_coarse_and_inverse
