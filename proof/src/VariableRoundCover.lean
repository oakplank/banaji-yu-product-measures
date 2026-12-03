import Mathlib

/-! Erdős–Kahane integer counts for an arbitrary known sequence of inverse
ratios. The proof reuses the finite rounding argument in SparseFrequencies. -/
namespace BanajiYu.Signed.Peaks
open Finset
open scoped BigOperators
noncomputable section

def gain (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a n*gain a n

private def rounded (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℤ := round (gain a n*x)

private lemma rounded_next {a : ℕ → ℝ} {x η : ℝ} (ha : ∀ j,0 ≤ a j) (n : ℕ)
    (hη : ∀ j,(1+a j)*η < 1/2)
    (h : |gain a n*x-(rounded a x n : ℝ)| ≤ η)
    (h' : |gain a (n+1)*x-(rounded a x (n+1) : ℝ)| ≤ η) :
    round (a n*(rounded a x n : ℝ)) = rounded a x (n+1) := by
  have r : gain a (n+1)*x = a n*(gain a n*x) := by rw [gain]; ring
  rw [r] at h'
  rw [abs_le] at h h'
  apply round_eq_iff.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 (ha n), mul_le_mul_of_nonneg_left h.2 (ha n),hη n]

private lemma rounded_error {a : ℕ → ℝ} {x : ℝ} (ha : ∀ j,0 ≤ a j) (n : ℕ) {B : ℕ} (hB : ∀ j,a j+2 ≤ 2*B) :
    rounded a x (n+1) - round (a n*(rounded a x n : ℝ)) ∈
      Finset.Icc (-(B : ℤ)) B := by
  have h := abs_le.mp (abs_sub_round (gain a n*x))
  have h' := abs_le.mp (abs_sub_round (gain a (n+1)*x))
  have h'' := abs_le.mp (abs_sub_round (a n*(rounded a x n : ℝ)))
  change -(1/2) ≤ gain a n*x-(rounded a x n : ℝ) ∧ gain a n*x-(rounded a x n : ℝ) ≤ 1/2 at h
  change -(1/2) ≤ gain a (n+1)*x-(rounded a x (n+1) : ℝ) ∧
    gain a (n+1)*x-(rounded a x (n+1) : ℝ) ≤ 1/2 at h'
  rw [show gain a (n+1)*x = a n*(gain a n*x) by rw [gain]; ring] at h'
  apply Finset.mem_Icc.mpr
  constructor
  · have : -(B : ℝ) ≤ (rounded a x (n+1) : ℝ) - round (a n*(rounded a x n : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left h.1 (ha n),hB n]
    exact_mod_cast this
  · have : (rounded a x (n+1) : ℝ) - round (a n*(rounded a x n : ℝ)) ≤ (B : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h.2 (ha n),hB n]
    exact_mod_cast this

private def paths (a : ℕ → ℝ) (K E : Finset ℤ) (S : Finset ℕ) : ℕ → Finset ℤ
  | 0 => K
  | n+1 => (paths a K E S n).biUnion fun k =>
      (if n ∈ S then E else {0}).image fun e => round (a n*(k : ℝ))+e

private lemma paths_card (a : ℕ → ℝ) (K E : Finset ℤ) (S : Finset ℕ) (n : ℕ) :
    (paths a K E S n).card ≤ K.card * E.card^((range n ∩ S).card) := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    let D : Finset ℤ := if n ∈ S then E else {0}
    have step : (paths a K E S (n+1)).card ≤ (paths a K E S n).card * D.card := by
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ paths a K E S n, D.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = _ := by simp
    apply step.trans
    apply (Nat.mul_le_mul_right D.card ih).trans
    by_cases h : n ∈ S
    · simp [D, h, Finset.range_add_one, Finset.insert_inter_of_mem, pow_succ, Nat.mul_assoc]
    · simp [D, h, Finset.range_add_one, Finset.insert_inter_of_notMem]

private lemma path_contains {a : ℕ → ℝ} {x η : ℝ} (ha : ∀ j,0 ≤ a j) (hη : ∀ j,(1+a j)*η < 1/2)
    {K : Finset ℤ} (hK : round x ∈ K) {B : ℕ} (hB : ∀ j,a j+2 ≤ 2*B)
    {S : Finset ℕ} (n : ℕ)
    (hg : ∀ j < n, j ∉ S →
      |gain a j*x-(rounded a x j : ℝ)| ≤ η ∧ |gain a (j+1)*x-(rounded a x (j+1) : ℝ)| ≤ η) :
    rounded a x n ∈ paths a K (Finset.Icc (-(B : ℤ)) B) S n := by
  induction n with
  | zero => simpa [rounded,paths,gain] using hK
  | succ n ih =>
    apply Finset.mem_biUnion.mpr
    refine ⟨rounded a x n, ih (fun j hj => hg j (by omega)), ?_⟩
    by_cases hn : n ∈ S
    · simp only [hn,ite_true,Finset.mem_image]
      exact ⟨_, rounded_error (x := x) ha n hB, by omega⟩
    · have good := hg n (by omega) hn
      simp [hn, rounded_next ha n hη good.1 good.2]

/-- All final integer centers with at most `r` undetermined transitions. -/
private def covers (a : ℕ → ℝ) (K E : Finset ℤ) (n r : ℕ) : Finset ℤ :=
  (range (r+1)).biUnion fun j => ((range n).powersetCard j).biUnion fun s => paths a K E s n

private lemma covers_card (a : ℕ → ℝ) (K E : Finset ℤ) (n r : ℕ) :
    (covers a K E n r).card ≤ K.card * ∑ j ∈ range (r+1), n.choose j * E.card^j := by
  calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ range (r+1), n.choose j * (K.card * E.card^j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ (range n).powersetCard j, K.card * E.card^j := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hs
          simpa [Finset.inter_eq_right.mpr sub,card] using paths_card a K E s n
        _ = _ := by simp [Finset.card_powersetCard]
    _ = _ := by rw [Finset.mul_sum]; congr 1; ext j; ring

/-- If at most `r` of the `n+1` distances to the nearest integer exceed
`η`, all such final frequencies are covered by this many unit intervals.
The initial integer can range over any specified finite set `K`. -/
theorem sparse_round_cover (a : ℕ → ℝ) (η : ℝ) (ha : ∀ j,0 ≤ a j) (hη : ∀ j,(1+a j)*η < 1/2)
    (B : ℕ) (hB : ∀ j,a j+2 ≤ 2*B) (K : Finset ℤ) (n r : ℕ) :
    ∃ F : Finset ℤ, F.card ≤ K.card * ∑ j ∈ range (2*r+1),
        n.choose j * (Finset.Icc (-(B : ℤ)) B).card^j ∧
      ∀ x : ℝ, round x ∈ K →
        ((range (n+1)).filter fun j => η < |gain a j*x-round (gain a j*x)|).card ≤ r →
        ∃ k ∈ F, |gain a n*x-k| ≤ 1/2 := by
  classical
  refine ⟨_, covers_card a K (Finset.Icc (-(B : ℤ)) B) n (2*r), ?_⟩
  intro x hx hb
  let bad := (range (n+1)).filter fun j => η < |gain a j*x-round (gain a j*x)|
  let S := (range n) ∩ (bad ∪ bad.image (fun i => i-1))
  have hcard : S.card ≤ 2*r := by
    calc
      _ ≤ (bad ∪ bad.image (fun i => i-1)).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ bad.card + bad.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ _ := by dsimp [bad]; omega
  have hs : S ∈ (range n).powersetCard S.card :=
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,rfl⟩
  have good (j : ℕ) (hj : j<n) (hjs : j∉S) :
      |gain a j*x-(rounded a x j : ℝ)| ≤ η ∧ |gain a (j+1)*x-(rounded a x (j+1) : ℝ)| ≤ η := by
    have hbad : j ∉ bad ∪ bad.image (fun i => i-1) := by
      intro h
      exact hjs (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr hj,h⟩)
    constructor
    · apply le_of_not_gt
      intro h
      exact hbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩))
    · apply le_of_not_gt
      intro h
      have hjb : j+1 ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
      exact hbad (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j+1,hjb,by omega⟩))
  refine ⟨rounded a x n, Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨S,hs,path_contains ha hη hx hB n good⟩⟩, abs_sub_round _⟩


end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.sparse_round_cover

