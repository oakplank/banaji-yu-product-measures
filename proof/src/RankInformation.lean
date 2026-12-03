import RankCost
import TailInformation

/-! For words with equal weights in each original type and cell, an inverse
multiplicity count bounds the actual mean entropy lost when disclosing rank. -/
namespace BanajiYu.Signed.Threshold
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal BigOperators
noncomputable section
variable {W K : Type*} [Fintype W]

theorem mapped_info (p : PMF W) (f : W → K) :
    nats (p.map f) = ∑ w,(p w).toReal * (-Real.log ((p.map f) (f w)).toReal) := by
  classical
  let B := univ.image f
  let I := fun k => -Real.log ((p.map f) k).toReal
  have mass (k) : ((p.map f) k).toReal = ∑ w,if f w=k then (p w).toReal else 0 := by
    simp only [PMF.map_apply,tsum_fintype]
    rw [ENNReal.toReal_sum (fun a _ => by split <;> simp [p.apply_ne_top a])]
    apply sum_congr rfl
    intro w _
    by_cases eqn : f w=k <;> simp [eqn,Ne.symm]
  have off (k) (hk : k ∉ B) : summand ((p.map f) k)=0 := by
    have ne (w) : f w ≠ k := fun h => hk (mem_image.mpr ⟨w,mem_univ _,h⟩)
    change ((p.map f) k).toReal*I k=0
    rw [mass k]
    simp only [ite_eq_right (ne _),sum_const_zero,zero_mul]
  have per (k) : summand ((p.map f) k) = ∑ w,if f w=k then (p w).toReal*I k else 0 := by
    change ((p.map f) k).toReal*I k=_
    rw [mass,sum_mul]
    exact sum_congr rfl fun w _ => by split <;> simp_all
  rw [nats,tsum_eq_sum off]
  simp_rw [per]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by simp [B,I]

theorem same_cell_mass (p : PMF W) (f : W → K) (same : ∀ u v,f u=f v → p u=p v) (w : W) :
    ((p.map f) (f w)).toReal = (p w).toReal*(multiplicity f (f w):ℝ) := by
  classical
  have per (v) : (if f w=f v then p v else 0) = if f v=f w then p w else 0 := by
    by_cases h : f v=f w
    · simp only [h,ite_true,same v w h]
    · simp only [h,Ne.symm h,ite_false]
  simp only [PMF.map_apply,tsum_fintype,per,← sum_filter,sum_const,nsmul_eq_mul,multiplicity,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  ring

theorem entropy_count_budget (p : PMF W) (f : W → K) (same : ∀ u v,f u=f v → p u=p v)
    (a : W → ℕ) (ha : ∀ w,0<a w) (Z : ℝ) (hZ : 0<Z)
    (cost : (∑ w,(1:ℝ)/((multiplicity f (f w):ℝ)*a w)) ≤ Z) :
    nats (p.map f) ≤ (∑ w,(p w).toReal*Real.log (a w))+Real.log Z := by
  classical
  let m := fun w => multiplicity f (f w)
  let v := fun w => (p w).toReal
  have total : ∑ w,v w=1 := by
    change ∑ w,(p w).toReal=1
    have h : ∑ w,p w = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun w _ => p.apply_ne_top w),h,ENNReal.toReal_one]
  have per (w : W) : v w * (-Real.log (v w*(m w:ℝ))-Real.log (a w)-Real.log Z) ≤
      ((1:ℝ)/((m w:ℝ)*a w))/Z-v w := by
    have hm0 : 0<m w := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hm : 0<(m w:ℝ) := Nat.cast_pos.mpr hm0
    have hA : 0<(a w:ℝ) := Nat.cast_pos.mpr (ha w)
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0≤v w) with zero|hp
    · change 0=v w at zero
      rw [← zero,zero_mul,sub_zero]
      positivity
    change 0<v w at hp
    let x := (v w*(m w:ℝ)*(a w:ℝ)*Z)⁻¹
    have hx : 0<x := by dsimp [x]; positivity
    have iden : -Real.log (v w*(m w:ℝ))-Real.log (a w)-Real.log Z=Real.log x := by
      rw [show x = (v w*(m w:ℝ)*(a w:ℝ)*Z)⁻¹ from rfl,Real.log_inv,
        Real.log_mul (by positivity) hZ.ne',Real.log_mul (mul_pos hp hm).ne' hA.ne']
      ring
    rw [iden]
    apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hp.le).trans_eq
    dsimp [x]
    field_simp [hp.ne',hA.ne',hm.ne',hZ.ne']
  rw [mapped_info p f]
  simp_rw [same_cell_mass p f same]
  have all := sum_le_sum (s := univ) (fun w _ => per w)
  simp only [mul_sub,sum_sub_distrib,← sum_div,← sum_mul,total,one_mul] at all
  have charge := (div_le_one hZ).mpr cost
  change (∑ w,v w*(-Real.log (v w*(m w:ℝ)))) ≤ (∑ w,v w*Real.log (a w))+Real.log Z
  change (∑ w,(1:ℝ)/((m w:ℝ)*a w))/Z ≤ 1 at charge
  linarith

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.mapped_info
#print axioms BanajiYu.Signed.Threshold.entropy_count_budget
