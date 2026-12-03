import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! Conditional entropy from small fine-cell masses on a large part of a law.
All entropy in this file uses natural logarithms. The row and column indices can
be the coarse and fine mesh cells of a bounded real sample. -/
namespace BanajiYu.Components
open Finset
noncomputable section

variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]

def row (p : I → J → ℝ) (i : I) := ∑ j, p i j

def entropy (p : I → J → ℝ) (i : I) := ∑ j, Real.negMulLog (p i j / row p i)

def heavy (p : I → J → ℝ) (t : ℝ) (i : I) : Finset J :=
  univ.filter (fun j => t * row p i < p i j)

omit [Fintype I] in
private lemma heavy_count (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    {t : ℝ} (ht : 0 < t) (i : I) :
    ((heavy p t i).card : ℝ) ≤ 1/t := by
  classical
  have hr : 0 ≤ row p i := sum_nonneg (fun _ _ => hp ..)
  by_cases h : row p i = 0
  · have hz (j) : p i j = 0 := le_antisymm ((single_le_sum (fun k _ => hp i k) (mem_univ j)).trans h.le) (hp ..)
    simp [heavy,h,hz,ht.le]
  · have hsum : ∑ _j ∈ heavy p t i, t*row p i ≤ row p i := calc
      _ ≤ ∑ j ∈ heavy p t i, p i j := sum_le_sum (fun _ hmem => (mem_filter.mp hmem).2.le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp i j)
    simp only [sum_const, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ ht]
    apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne hr (Ne.symm h))).mp
    linarith only [show ((heavy p t i).card:ℝ) * t * row p i ≤ row p i by linarith]

omit [Fintype I] in
/-- The loss below minus log t in a coarse cell is charged to its heavy fine cells. -/
theorem row_deficit (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    {t : ℝ} (ht : 0 < t) (hlt : t ≤ 1) (i : I) :
    row p i * max 0 (-Real.log t - entropy p i) ≤
      (-Real.log t) * ∑ j ∈ heavy p t i, p i j := by
  classical
  let s := row p i
  let L := -Real.log t
  have hs : 0 ≤ s := sum_nonneg (fun _ _ => hp ..)
  have hL : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos ht.le hlt)
  have hpos : 0 ≤ L * ∑ j ∈ heavy p t i, p i j := mul_nonneg hL (sum_nonneg (fun _ _ => hp ..))
  by_cases hs0 : s = 0
  · change s*_ ≤ _
    rw [hs0,zero_mul]
    exact hpos
  have hs' := lt_of_le_of_ne hs (Ne.symm hs0)
  have per (j : J) : (if j ∈ heavy p t i then 0 else L*p i j) ≤ s*Real.negMulLog (p i j / s) := by
    have hle : p i j ≤ s := single_le_sum (fun k _ => hp i k) (mem_univ j)
    by_cases h : j ∈ heavy p t i
    · rw [ite_eq_left h]
      exact mul_nonneg hs (Real.negMulLog_nonneg (div_nonneg (hp ..) hs) ((div_le_one hs').mpr hle))
    · rw [ite_eq_right h]
      by_cases hz : p i j = 0
      · simp [hz]
      have hprob : 0 < p i j / s := div_pos (lt_of_le_of_ne (hp ..) (Ne.symm hz)) hs'
      have hpr : p i j / s ≤ t := (div_le_iff₀ hs').mpr
        (le_of_not_gt (fun hg => h (mem_filter.mpr ⟨mem_univ j,hg⟩)))
      have hm := mul_le_mul_of_nonneg_right (neg_le_neg (Real.log_le_log hprob hpr)) (hp i j)
      rw [Real.negMulLog_def]
      dsimp [L]
      calc
        _ ≤ (-Real.log (p i j/s))*p i j := hm
        _ = _ := by field_simp
  have per' (j : J) : L*p i j ≤ s*Real.negMulLog (p i j / s) +
      (if j ∈ heavy p t i then L * p i j else 0) := by
    have h := per j
    by_cases hj : j ∈ heavy p t i <;> simp [hj] at h ⊢ <;> linarith
  have total := sum_le_sum (s := univ) (fun j _ => per' j)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_filter] at total
  have heq : univ.filter (fun j => j ∈ heavy p t i) = heavy p t i := by ext; simp
  rw [heq,← mul_sum] at total
  change L*s ≤ s*entropy p i + L*_ at total
  change s*max 0 (L-entropy p i) ≤ _
  rw [mul_max_of_nonneg _ _ hs,mul_zero,max_le_iff]
  exact ⟨hpos,by linarith⟩

/-- If each prefix reaches at most C coarse cells and its retained tail gives
mass at most u to each fine cell, the total heavy-cell mass is at most the
discarded probability plus C*u/t. Both coarse and fine grids stay fixed. -/
theorem heavy_mass (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (g : Z → I → J → ℝ)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (prob : ∑ z, w z = 1)
    (S : Z → Finset I) (C : ℕ) (hc : ∀ z, (S z).card ≤ C)
    (support : ∀ z i j, i ∉ S z → g z i j = 0)
    {u e t : ℝ} (hu : 0 ≤ u) (ht : 0 < t)
    (cap : ∀ z i j, g z i j ≤ w z*u)
    (sub : ∀ i j, (∑ z, g z i j) ≤ p i j)
    (lost : (∑ i, ∑ j, (p i j-∑ z, g z i j)) ≤ e) :
    (∑ i, ∑ j ∈ heavy p t i, p i j) ≤ e + C*u/t := by
  classical
  let H := heavy p t
  have each (z : Z) (i : I) : (∑ j ∈ H i, g z i j) ≤ w z*u/t := calc
    _ ≤ ∑ _j ∈ H i, w z*u := sum_le_sum (fun j _ => cap z i j)
    _ = (H i).card*(w z*u) := by simp
    _ ≤ (1/t)*(w z*u) := mul_le_mul_of_nonneg_right (heavy_count p hp ht i) (mul_nonneg (hw z) hu)
    _ = _ := by ring
  have allRows (z : Z) : (∑ i, ∑ j ∈ H i, g z i j) ≤ w z*(C*u/t) := calc
    _ = ∑ i ∈ S z, ∑ j ∈ H i, g z i j := (sum_subset (subset_univ _) (by
      intro i _ hi; simp [fun j => support z i j hi])).symm
    _ ≤ ∑ _i ∈ S z, w z*u/t := sum_le_sum (fun i _ => each z i)
    _ = ((S z).card:ℝ)*(w z*u/t) := by simp
    _ ≤ (C:ℝ)*(w z*u/t) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc z))
      (div_nonneg (mul_nonneg (hw z) hu) ht.le)
    _ = _ := by ring
  have kept : (∑ i, ∑ j ∈ H i, ∑ z, g z i j) ≤ C*u/t := by
    calc
      _ = ∑ z, ∑ i, ∑ j ∈ H i, g z i j := by
        simp_rw [sum_comm (s := H _) (t := univ)]
        rw [sum_comm]
      _ ≤ ∑ z, w z*(C*u/t) := sum_le_sum (fun z _ => allRows z)
      _ = _ := by rw [← sum_mul,prob,one_mul]
  have err : (∑ i, ∑ j ∈ H i, (p i j-∑ z, g z i j)) ≤ e :=
    (sum_le_sum (fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ (H i))
      (fun j _ _ => sub_nonneg.mpr (sub i j)))).trans lost
  calc
    _ = ∑ i, ∑ j ∈ H i, ((p i j-∑ z, g z i j) + ∑ z, g z i j) := by simp [H]
    _ = _ := by simp_rw [sum_add_distrib]
    _ ≤ _ := add_le_add err kept

/-- If the mean entropy is near L and the mean deficit below L is small, few
components can have entropy above any fixed U>L. -/
theorem upper_exception (w h : I → ℝ) (hw : ∀ i, 0 ≤ w i) (prob : ∑ i, w i = 1)
    {L U a e : ℝ} (hU : L < U) (mean : ∑ i, w i*h i ≤ L+a)
    (deficit : ∑ i, w i*max 0 (L-h i) ≤ e) :
    (∑ i ∈ univ.filter (fun i => U ≤ h i), w i) ≤ (a+e)/(U-L) := by
  classical
  have per (i : I) : (if U ≤ h i then w i*(U-L) else 0) ≤
      w i*(h i-L)+w i*max 0 (L-h i) := by
    by_cases hle : U ≤ h i
    · rw [ite_eq_left hle]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (hw i)).trans
        (le_add_of_nonneg_right (mul_nonneg (hw i) (le_max_left ..)))
    · rw [ite_eq_right hle,← mul_add]
      exact mul_nonneg (hw i) (by linarith [le_max_right (0:ℝ) (L-h i)])
  have tot := sum_le_sum (s := univ) (fun i _ => per i)
  rw [← sum_filter, ← sum_mul,sum_add_distrib] at tot
  simp_rw [mul_sub] at tot
  rw [sum_sub_distrib, ← sum_mul,prob,one_mul] at tot
  exact (le_div_iff₀ (sub_pos.mpr hU)).mpr (by linarith)

end
end BanajiYu.Components

#print axioms BanajiYu.Components.row_deficit
#print axioms BanajiYu.Components.heavy_mass
#print axioms BanajiYu.Components.upper_exception
