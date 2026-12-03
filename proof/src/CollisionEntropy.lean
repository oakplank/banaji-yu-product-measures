import RankInformation

/-! Restricted collisions give the entropy of the full observed cell law.
A high-probability set of words is enough. No lower bound on every cell mass is used. -/
namespace BanajiYu.Signed.Threshold
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal BigOperators
noncomputable section

theorem entropy_of_restricted_collision {W K : Type*} [Fintype W] (p : PMF W) (f : W → K)
    (same : ∀ u v,f u=f v → p u=p v) (good : Finset W) (Q : ℝ) (hQ : 0<Q)
    (small : (∑ w ∈ good,(p w).toReal*((p.map f) (f w)).toReal) ≤ Q) :
    (∑ w ∈ good,(p w).toReal)*Real.log ((∑ w ∈ good,(p w).toReal)/Q) ≤ nats (p.map f) := by
  classical
  let a := fun w => (p w).toReal
  let b := fun w => ((p.map f) (f w)).toReal
  let G := ∑ w ∈ good,a w
  have hn (w) : 0≤a w*(-Real.log (b w)) := mul_nonneg ENNReal.toReal_nonneg
    (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
      ((ENNReal.toReal_le_toReal ((p.map f).apply_ne_top _) ENNReal.one_ne_top).mpr ((p.map f).coe_le_one _))))
  rw [mapped_info]
  change G*Real.log (G/Q) ≤ ∑ w,a w*(-Real.log (b w))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ good) (fun w _ _ => hn w))
  by_cases zero : G=0
  · rw [zero,zero_mul]
    exact sum_nonneg fun w _ => hn w
  have hG : 0<G := lt_of_le_of_ne (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Ne.symm zero)
  let v := G/Q
  have hv : 0<v := div_pos hG hQ
  have per (w : W) : a w*(Real.log v+1)-v*(a w*b w) ≤ a w*(-Real.log (b w)) := by
    rcases eq_or_lt_of_le (show 0≤a w from ENNReal.toReal_nonneg) with hz|ha
    · change 0=a w at hz
      rw [← hz]
      ring_nf
      exact le_rfl
    change 0<a w at ha
    have hb : 0<b w := by
      dsimp only [b]
      rw [same_cell_mass p f same]
      have card : 0 < multiplicity f (f w) := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      exact mul_pos ha (Nat.cast_pos.mpr card)
    have logle := Real.log_le_sub_one_of_pos (mul_pos hb hv)
    rw [Real.log_mul hb.ne' hv.ne'] at logle
    nlinarith [mul_le_mul_of_nonneg_left logle ha.le]
  have sum := sum_le_sum (s := good) (fun w _ => per w)
  simp only [sum_sub_distrib,← sum_mul,← mul_sum] at sum
  change G*(Real.log v+1)-v*(∑ w ∈ good,a w*b w) ≤ ∑ w ∈ good,a w*(-Real.log (b w)) at sum
  have cancel : v*Q=G := div_mul_cancel₀ _ hQ.ne'
  have res := mul_le_mul_of_nonneg_left small hv.le
  change v*(∑ w ∈ good,a w*b w) ≤ v*Q at res
  change G*Real.log v ≤ _
  linarith

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.entropy_of_restricted_collision
