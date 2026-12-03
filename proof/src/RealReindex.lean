import RealAlphabet
import PhaseProjection

/-! Decode the finite shape at each sampled time into the original sequence
of retired words. The resulting digit sum has the original signed coefficients. -/
namespace BanajiYu.Signed.RealClock
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n) (τ : ℝ) (hτ : 0≤τ) (P : Paths C)

abbrev atStep (j : ℕ) := (step C τ hτ)^[j] P
abbrev shapeAt (j : ℕ) := shape C τ (atStep C τ hτ P j)

theorem count_at (j : ℕ) (i : Fin k) : (shapeAt C τ hτ P j i).1.val =
    cuts C P τ i (j+1)-cuts C P τ i j := by
  change cut ((atStep C τ hτ P j) i) τ = cut (P i) ((↑(j+1):ℝ)*τ)-cut (P i) (j*τ)
  rw [atStep,iterate_step,show (↑(j+1):ℝ)*τ = j*τ+τ by push_cast; ring,
    cut_add (P i) (j*τ) τ (mul_nonneg (Nat.cast_nonneg j) hτ) hτ,Nat.add_sub_cancel_left]

theorem rule_at (j : ℕ) (i : Fin k) (a : Fin (shapeAt C τ hτ P j i).1.val) :
    lookup C τ (shapeAt C τ hτ P j) i a = (P i).rule (cuts C P τ i j+a.val) := by
  change ((atStep C τ hτ P j) i).rule a.val = _
  exact congrArg (fun Q : State (C i).sys n => Q.rule a.val) (iterate_step C τ hτ j P i)

def unpack (j : ℕ) (z : Picks C τ (shapeAt C τ hτ P j)) : Tuple C P τ j := fun i a =>
  let b := (finCongr (count_at C τ hτ P j i)).symm a
  let x := z i b
  ⟨x.val,x.2.trans (congrArg (fun R => label (C i).sys (C i).q R.thick) (rule_at C τ hτ P j i b))⟩

theorem unpack_value (j : ℕ) (z : Picks C τ (shapeAt C τ hτ P j)) (i : Fin k)
    (a : Fin (shapeAt C τ hτ P j i).1.val) :
    (unpack C τ hτ P j z i ((finCongr (count_at C τ hτ P j i)) a)).val = (z i a).val := by
  let e := finCongr (count_at C τ hτ P j i)
  change (z i (e.symm (e a))).val = _
  rw [e.symm_apply_apply]

theorem unpack_injective (j : ℕ) : Function.Injective (unpack C τ hτ P j) := by
  intro z w same
  funext i a
  apply Subtype.ext
  rw [← unpack_value C τ hτ P j z i a,← unpack_value C τ hτ P j w i a,same]

theorem step_coordinate (j : ℕ) (z : Picks C τ (shapeAt C τ hτ P j)) (i : Fin k) :
    (Real.exp (-τ))^j * vectorDigit C τ (atStep C τ hτ P j) (shapeAt C τ hτ P j) z i =
      sign (P i)*Real.exp (P i).age * ∑ a : Fin (cuts C P τ i (j+1)-cuts C P τ i j),
        weight (P i) (cuts C P τ i j+a.val)*thickOffset (S := (C i).sys)
          ((P i).rule (cuts C P τ i j+a.val)) (unpack C τ hτ P j z i a).val := by
  let Q := atStep C τ hτ P j i
  let c := cuts C P τ i j
  let r := shapeAt C τ hτ P j
  let e := finCongr (count_at C τ hτ P j i)
  have htime : 0≤(j:ℝ)*τ := mul_nonneg (Nat.cast_nonneg j) hτ
  have oriented : sign Q*Real.exp Q.age = Real.exp (j*τ)*(sign (P i)*Real.exp (P i).age*weight (P i) c) := by
    dsimp only [Q,atStep]
    rw [iterate_step]
    exact sign_level (P i) (j*τ) htime
  have joined (a : ℕ) : weight (P i) (c+a) = weight (P i) c*weight Q a := by
    dsimp only [Q,atStep]
    rw [iterate_step]
    exact weight_advance (P i) (j*τ) htime a
  have canceled : Real.exp (-τ)^j*Real.exp (j*τ) = 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_add,show (j:ℝ)* -τ+j*τ = 0 by ring,Real.exp_zero]
  unfold vectorDigit
  change Real.exp (-τ)^j*((sign Q*Real.exp Q.age)*∑ a : Fin (r i).1.val,
      weight Q a*thickOffset (S := (C i).sys) (lookup C τ r i a) (z i a).val) = _
  rw [oriented,← mul_assoc,← mul_assoc,canceled,one_mul,mul_assoc]
  apply congrArg ((sign (P i)*Real.exp (P i).age)* ·)
  rw [mul_sum]
  apply Fintype.sum_equiv e
  intro a
  rw [unpack_value C τ hτ P j z i a]
  have eqOff := congrArg (fun R => thickOffset (S := (C i).sys) R (z i a).val) (rule_at C τ hτ P j i a)
  change weight (P i) c*(weight Q a*thickOffset (S := (C i).sys) (lookup C τ r i a) (z i a).val) =
    weight (P i) (c+a.val)*thickOffset (S := (C i).sys) ((P i).rule (c+a.val)) (z i a).val
  rw [eqOff,joined,mul_assoc]

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.unpack_injective
#print axioms BanajiYu.Signed.RealClock.step_coordinate
