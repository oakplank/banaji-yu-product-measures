import RankWords

/-! If two original affine words have the same type and physical cell, their
outputs with any two bounded original tails are close at that word's own scale. -/
namespace BanajiYu.Signed.Threshold
open Finset Set
noncomputable section
variable {ι : Type*} (S : System ι) {n : ℕ}

theorem matched_outputs {u v : Word ι n} (same : typeCell S u=typeCell S v)
    {x y B h : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (small : |(wordMap S u).scale| ≤ h) :
    |(wordMap S u).eval x-(wordMap S v).eval y| < (1+2*B)*h := by
  have typeEq : kind u=kind v := congrArg Prod.fst same
  have cellEq : Signed.cell S u=Signed.cell S v := congrArg Prod.snd same
  have scaleEq := scale_eq_of_type S typeEq
  let a := (wordMap S u).scale
  let b := |a|
  let t := (wordMap S u).shift
  let z := (wordMap S v).shift
  have hb : 0<b := abs_pos.mpr (scale_ne S _)
  have sameBin : ⌊t/b⌋=⌊z/b⌋ := by simpa only [Signed.cell,← scaleEq] using cellEq
  have hi := Int.lt_floor_add_one (t/b)
  have lo := Int.floor_le (t/b)
  rw [sameBin] at hi lo
  have close : |(t-z)/b| < 1 := by
    rw [sub_div,abs_lt]
    constructor <;> linarith [Int.floor_le (z/b),Int.lt_floor_add_one (z/b)]
  rw [abs_div,abs_of_pos hb,div_lt_iff₀ hb,one_mul] at close
  have diff := (abs_sub x y).trans (add_le_add hx hy)
  rw [show (wordMap S u).eval x-(wordMap S v).eval y = (t-z)+a*(x-y) by
    dsimp [Aff.eval,t,z,a]; rw [← scaleEq]; ring]
  calc
    _ ≤ |t-z|+b*|x-y| := by simpa only [abs_mul] using abs_add_le (t-z) (a*(x-y))
    _ < b+b*(B+B) := add_lt_add_of_lt_of_le close (mul_le_mul_of_nonneg_left diff hb.le)
    _ = (1+2*B)*b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left small (by linarith [(abs_nonneg x).trans hx])

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.matched_outputs
