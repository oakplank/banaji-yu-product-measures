import Mathlib

/-! The first unequal retained binary digit stays separated after all later
digits, including signed translations. -/
namespace BanajiYu.Signed.Thin
open Finset Filter
noncomputable section

def bit (a : ℝ) (u : Bool) : ℝ := if u then a else 0
def binary (a : ℕ → ℝ) (u : ℕ → Bool) := ∑' j,bit (a j) (u j)

theorem bit_bound (a : ℝ) (u : Bool) : |bit a u| ≤ |a| := by cases u <;> simp [bit]
theorem difference_bound (a : ℝ) (u v : Bool) : |bit a u-bit a v| ≤ |a| := by cases u <;> cases v <;> simp [bit]
theorem differing (a : ℝ) {u v : Bool} (hne : u ≠ v) : |bit a u-bit a v| = |a| := by
  cases u <;> cases v <;> simp_all [bit]

theorem first_bit_gap {a : ℕ → ℝ} (summ : Summable fun j => |a j|) (u v : ℕ → Bool) (n : ℕ)
    (before : ∀ j < n,bit (a j) (u j)=bit (a j) (v j)) (diff : u n ≠ v n)
    (decay : ∀ k : ℕ,|a (k+(n+1))| ≤ (|a n|/4)*(1/4:ℝ)^k) :
    2/3*|a n| ≤ |binary a u-binary a v| := by
  let d := fun j => bit (a j) (u j)-bit (a j) (v j)
  let tail := ∑' k : ℕ,d (k+(n+1))
  have su (x : ℕ → Bool) : Summable (fun j => bit (a j) (x j)) :=
    summ.of_norm_bounded fun j => bit_bound (a j) (x j)
  have dv : Summable d := (su u).sub (su v)
  have zero : ∑ j ∈ range n,d j=0 := sum_eq_zero fun j hj => sub_eq_zero.mpr (before j (mem_range.mp hj))
  have split : binary a u-binary a v=d n+tail := by
    rw [binary,binary,← (su u).tsum_sub (su v)]
    change (∑' j,d j)=_
    rw [← dv.sum_add_tsum_nat_add (n+1),sum_range_succ,zero,zero_add]
  have small := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) < 1)).mul_left (|a n|/4)) (f := fun k => d (k+(n+1)))
    (fun k => (difference_bound _ _ _).trans (decay k))
  change |tail| ≤ _ at small
  norm_num at small
  have tri : |d n| ≤ |d n+tail|+|tail| := by
    calc
      |d n| = |(d n+tail)+(-tail)| := by rw [add_neg_cancel_right]
      _ ≤ _ := by simpa only [abs_neg] using abs_add_le (d n+tail) (-tail)
  have hd : |d n|=|a n| := differing (a n) diff
  rw [split]
  linarith

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.first_bit_gap

