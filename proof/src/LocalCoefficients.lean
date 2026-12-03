import OriginalTangent
import ProductCutBounds

/-! All coefficient and ratio bounds are uniform over the original moving cuts of one positive box. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Coding Bands Chart
open scoped BigOperators ENNReal
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C)

abbrev macroMultiplier (N j : ℕ) (i : Fin (k+1)) :=
  multiplier (P i) (macroTime τ N j) (macroTime_nonneg τ hτ N j)

theorem multiplier_budget (N j : ℕ) (i : Fin (k+1)) :
    (coordBudget C)⁻¹≤|macroMultiplier C τ hτ P N j i| ∧ |macroMultiplier C τ hτ P N j i|≤coordBudget C := by
  have h := multiplier_bounds (P i) (macroTime τ N j) (macroTime_nonneg τ hτ N j)
  rw [Real.exp_neg] at h
  exact ⟨(inv_anti₀ (Real.exp_pos _) (coord_budgets C i).1).trans h.1,h.2.trans (coord_budgets C i).1⟩

theorem coeff_at_center (N j : ℕ) (z : addresses C τ P N j) (i : Fin (k+1)) :
    levelCoeff C (windowStart C τ hτ N P j 0) (slopeAt C τ P N j z) i=
      macroMultiplier C τ hτ P N j i/center C τ P N j z i := by
  rw [levelCoeff,slopeAt,macro_start,macroMultiplier,multiplier,div_eq_mul_inv]
  ring

theorem coeff_bounds {K l D g y : ℝ} (kp : 0<K) (lp : 0<l) (yl : l≤y) (yu : y≤D)
    (gl : K⁻¹≤|g|) (gu : |g|≤K) : K⁻¹/D≤|g/y| ∧ |g/y|≤K/l := by
  rw [abs_div,abs_of_pos (lp.trans_le yl)]
  exact ⟨div_le_div₀ (abs_nonneg _) gl (lp.trans_le yl) yu,div_le_div₀ kp.le gu lp yl⟩

theorem coeff_ratio_both {K g h : ℝ} (kp : 0<K) (gl : K⁻¹≤|g|) (gu : |g|≤K)
    (hl : K⁻¹≤|h|) (hu : |h|≤K) : 1/K^2≤|h/g| ∧ |h/g|≤K^2 := by
  rw [abs_div]
  have ip := inv_pos.mpr kp
  constructor
  · calc _ = K⁻¹/K := by rw [pow_two]; field_simp
         _ ≤ _ := div_le_div₀ (abs_nonneg _) hl (ip.trans_le gl) gu
  · calc _ ≤ K/K⁻¹ := div_le_div₀ kp.le hu ip gl
         _ = _ := by rw [div_inv_eq_mul,pow_two]

theorem coeff_ratio {g h u v : ℝ} (gn : g≠0) (un : u≠0) (vn : v≠0) :
    (h/v)/(g/u)=(h/g)*u/v := by field_simp

theorem positive_ratio_bound {a u v D l : ℝ} (lp : 0<l) (vl : l≤v) (up : 0≤u) (hi : u≤D) :
    |a*u/v|≤|a| *D/l := by
  rw [abs_div,abs_mul,abs_of_nonneg up,abs_of_pos (lp.trans_le vl)]
  exact div_le_div₀ (mul_nonneg (abs_nonneg _) (up.trans hi)) (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) lp vl

theorem ratio_placement {K l D H V a x y u v : ℝ} (kp : 0<K) (lp : 0<l) (dp : 0≤D) (hp : 0≤H) (_vp : 0<V)
    (ah : |a|≤K^2) (sc : H≤1/V) (yl : l≤y) (vl : l≤v) (xb : |x|≤D)
    (ux : |u-x|≤H*K^2) (vy : |v-y|≤H*K^2) :
    |a*u/v-a*x/y|≤(K^2*(K^2/l+D*K^2/l^2))/V := by
  apply (ratio_error lp yl vl xb ux vy).trans
  calc _ ≤ K^2*((H*K^2)/l+D*(H*K^2)/l^2) := mul_le_mul_of_nonneg_right ah (by positivity)
       _ = H*(K^2*(K^2/l+D*K^2/l^2)) := by ring
       _ ≤ (1/V)*(K^2*(K^2/l+D*K^2/l^2)) := mul_le_mul_of_nonneg_right sc (by positivity)
       _ = _ := by ring

theorem coordinates_near_center {H K l D : ℝ} (lpos : 0<l) (small : H*K^2≤ min l 1)
    {x y : Fin (k+1) → ℝ} (inside : ∀ i,2*l≤y i ∧ y i≤D-1) (close : ∀ i,|x i-y i|≤H*K^2) :
    (∀ i,l≤x i ∧ x i≤D) ∧ ∀ i,l≤y i ∧ y i≤D := by
  constructor <;> intro i
  · obtain ⟨a,b⟩ := abs_le.mp (close i)
    obtain ⟨c,d⟩ := inside i
    have one := small.trans (min_le_right ..)
    have floor := small.trans (min_le_left ..)
    constructor <;> linarith
  · obtain ⟨a,b⟩ := inside i
    constructor <;> linarith

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.multiplier_budget
#print axioms BanajiYu.Signed.RealClock.coeff_at_center
#print axioms BanajiYu.Signed.RealClock.ratio_placement
#print axioms BanajiYu.Signed.RealClock.coordinates_near_center
