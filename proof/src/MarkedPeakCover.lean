import VariableRoundCover

/-! Empty chunks give unrestricted errors. A large product of the true
marked cosine factors forces all remaining but a controlled number of
integer transitions. The subset coding costs one bit per chunk. -/
namespace BanajiYu.Signed.Peaks
open Finset
open scoped BigOperators
noncomputable section

private lemma cos_small_of_round_error {η z : ℝ} (hη : 0 ≤ η)
    (h : η < |z - round z|) : |Real.cos (z*Real.pi)| ≤ Real.cos (η*Real.pi) := by
  let u := z - (round z : ℝ)
  have hu : |u| ≤ 1/2 := abs_sub_round _
  have hπ := Real.pi_pos
  have shift : |Real.cos (z*Real.pi)| = |Real.cos (u*Real.pi)| := by
    have hz : z*Real.pi = u*Real.pi+(round z : ℝ)*Real.pi := by dsimp [u]; ring
    rw [hz,Real.cos_add_int_mul_pi,abs_mul,abs_zpow]
    simp
  have hab : |u| * Real.pi ≤ Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_right hu hπ.le]
  have hz : Real.cos (u*Real.pi) = Real.cos (|u| * Real.pi) := by
    conv_rhs => rw [← abs_of_pos hπ, ← abs_mul, Real.cos_abs]
  rw [shift,hz,abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg (abs_nonneg u) hπ.le],hab⟩)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_right h.le hπ.le


theorem few_marked_errors (z : ℕ → ℝ) (M : Finset ℕ) (r : ℕ) {η : ℝ} (he : 0 ≤ η) (hu : η ≤ 1/2)
    (peak : Real.cos (η*Real.pi)^(r+1) < ∏ j ∈ M,|Real.cos (z j*Real.pi)|) :
    (M.filter fun j => η < |z j-round (z j)|).card ≤ r := by
  classical
  let bad := M.filter fun j => η < |z j-round (z j)|
  change bad.card ≤ r
  by_contra! h
  have pos : 0 ≤ Real.cos (η*Real.pi) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [mul_nonneg he Real.pi_pos.le,Real.pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_right hu Real.pi_pos.le]
  apply peak.not_ge
  calc
    _ ≤ ∏ j ∈ M,(if η < |z j-round (z j)| then Real.cos (η*Real.pi) else 1) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j _
      split
      next hj => exact cos_small_of_round_error he hj
      next => exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    _ = Real.cos (η*Real.pi)^bad.card := by simp [Finset.prod_ite,bad]
    _ ≤ _ := pow_le_pow_of_le_one pos (Real.cos_le_one _) (by omega)

theorem subset_count (n q e : ℕ) (h : q ≤ n) (he : 1 ≤ e) :
    (∑ j ∈ range (q+1),n.choose j*e^j) ≤ 2^n*e^q := by
  calc
    _ ≤ ∑ j ∈ range (q+1),n.choose j*e^q := sum_le_sum fun j hj =>
      Nat.mul_le_mul_left _ (pow_le_pow_right₀ he (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = (∑ j ∈ range (q+1),n.choose j)*e^q := (sum_mul ..).symm
    _ ≤ (∑ j ∈ range (n+1),n.choose j)*e^q := Nat.mul_le_mul_right _ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega))
    _ = _ := by rw [Nat.sum_range_choose]

theorem marked_sparse_cover (a : ℕ → ℝ) (ha : ∀ j,0 ≤ a j) {η : ℝ} (he : 0 ≤ η) (hu : η ≤ 1/2)
    (small : ∀ j,(1+a j)*η < 1/2) (B : ℕ) (hB : ∀ j,a j+2 ≤ 2*B)
    (K : Finset ℤ) (n q r : ℕ) (M : Finset ℕ) (miss : (range (n+1) \ M).card ≤ q) (few : 2*(q+r) ≤ n) :
    ∃ F : Finset ℤ,F.card ≤ K.card*(2^n*(Icc (-(B:ℤ)) B).card^(2*(q+r))) ∧ ∀ x : ℝ,round x ∈ K →
      Real.cos (η*Real.pi)^(r+1) < ∏ j ∈ M,|Real.cos ((gain a j*x)*Real.pi)| →
      ∃ z ∈ F,|gain a n*x-z| ≤ 1/2 := by
  classical
  obtain ⟨F,count,cover⟩ := sparse_round_cover a η ha small B hB K n (q+r)
  have card : 1 ≤ (Icc (-(B:ℤ)) B).card := card_pos.mpr ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  refine ⟨F,count.trans (Nat.mul_le_mul_left _ (subset_count n _ _ few card)),?_⟩
  intro x hx peak
  apply cover x hx
  let pred := fun j => η < |gain a j*x-round (gain a j*x)|
  have bad := few_marked_errors (fun j => gain a j*x) M r he hu peak
  have sub : (range (n+1)).filter pred ⊆ (range (n+1) \ M) ∪ M.filter pred := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    by_cases hm : j ∈ M
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,hp⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hm⟩)
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add miss bad)

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.marked_sparse_cover

