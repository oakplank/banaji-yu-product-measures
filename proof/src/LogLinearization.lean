import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! On a positive interval, the two tangent inequalities for the
logarithm bound its first-order remainder by a quadratic expression. -/
namespace BanajiYu.Signed.Bands
open Finset
noncomputable section

theorem log_remainder {x y l h : ℝ} (lp : 0<l) (xl : l≤x) (yl : l≤y) (close : |x-y|≤h) :
    |Real.log x-Real.log y-(x-y)/y|≤h^2/l^2 := by
  have xp := lp.trans_le xl
  have yp := lp.trans_le yl
  have upper := Real.log_le_sub_one_of_pos (div_pos xp yp)
  have lower := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div xp.ne' yp.ne'] at upper
  rw [Real.log_div yp.ne' xp.ne'] at lower
  have eq₁ : x/y-1=(x-y)/y := by field_simp
  have eq₂ : y/x-1=(y-x)/x := by field_simp
  rw [eq₁] at upper
  rw [eq₂] at lower
  rw [abs_of_nonpos (sub_nonpos.mpr upper)]
  calc
    _ ≤ (x-y)/y+(y-x)/x := by linarith
    _ = (x-y)^2/(x*y) := by field_simp; ring
    _ ≤ _ := div_le_div₀ (by positivity) (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) close 2)
      (sq_pos_of_pos lp) (by rw [pow_two]; exact mul_le_mul xl yl lp.le xp.le)

variable {I : Type*} [Fintype I]
def sumLog (x : I → ℝ) := ∑ i,Real.log (x i)
def logTangent (y x : I → ℝ) := sumLog y+∑ i,(x i-y i)/y i

theorem sum_log_remainder (x y : I → ℝ) {l h : ℝ} (hp : 0<l) (xl : ∀ i,l≤x i) (yl : ∀ i,l≤y i)
    (close : ∀ i,|x i-y i|≤h) : |sumLog x-logTangent y x|≤Fintype.card I*(h^2/l^2) := by
  rw [logTangent,sumLog,sumLog,show (∑ i,Real.log (x i))-((∑ i,Real.log (y i))+∑ i,(x i-y i)/y i)=
    ∑ i,(Real.log (x i)-Real.log (y i)-(x i-y i)/y i) by rw [sum_sub_distrib,sum_sub_distrib]; ring]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => log_remainder hp (xl i) (yl i) (close i))).trans_eq
    (by simp [nsmul_eq_mul]))

end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.log_remainder
#print axioms BanajiYu.Signed.Bands.sum_log_remainder

