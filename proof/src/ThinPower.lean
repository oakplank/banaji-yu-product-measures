import ThinCylinders

/-! An interval estimate on late geometric radii gives a uniform power
bound on all intervals of the same probability law. -/
namespace BanajiYu.Signed.Thin
open Set Finset Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology
noncomputable section

theorem bracket {b r : ℝ} {L : ℕ} (hb : 0 < b) (hlt : b < 1) (hr : 0 < r) (hle : r ≤ b^L) :
    ∃ k : ℕ,L ≤ k ∧ r ≤ b^k ∧ b*b^k ≤ r := by
  classical
  have ex := exists_pow_lt_of_lt_one hr hlt
  let N := Nat.find ex
  have hn : b^N < r := Nat.find_spec ex
  have above : L < N := by
    by_contra! h
    exact (not_lt_of_ge (hle.trans (pow_le_pow_of_le_one hb.le hlt.le h))) hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  refine ⟨k,by omega,le_of_not_gt (Nat.find_min ex (show k < N by omega)),?_⟩
  rw [hk,pow_succ,mul_comm] at hn
  exact hn.le

theorem geometric_power (ν : Measure ℝ) [IsProbabilityMeasure ν] {A b s : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hlt : b < 1) (hs : 0 < s)
    (late : ∀ᶠ n : ℕ in atTop,∀ y,ν.real (ball y (A*b^n)) ≤ (b^s)^n) :
    ∃ K : ℝ≥0,∀ y r,0 < r → ν (ball y r) ≤ ENNReal.ofReal ((K:ℝ)*r^s) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp late
  let a := A*b^L
  let c := A*b
  have ha : 0 < a := mul_pos hA (pow_pos hb _)
  have hc : 0 < c := mul_pos hA hb
  have ap := Real.rpow_pos_of_pos ha s
  have cp := Real.rpow_pos_of_pos hc s
  let K := max (a^s)⁻¹ (c^s)⁻¹
  have hp : 0 ≤ K := (inv_pos.mpr ap).le.trans (le_max_left ..)
  refine ⟨⟨K,hp⟩,?_⟩
  intro y r hr
  rw [← ofReal_measureReal (μ := ν) (s := ball y r)]
  apply ENNReal.ofReal_le_ofReal
  change ν.real (ball y r) ≤ K*r^s
  have rp := (Real.rpow_pos_of_pos hr s).le
  by_cases big : a ≤ r
  · calc
      _ ≤ 1 := by simp
      _ ≤ (a^s)⁻¹*r^s := (one_le_inv_mul₀ ap).mpr (Real.rpow_le_rpow ha.le big hs.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) rp
  · have low : r/A ≤ b^L := (div_le_iff₀ hA).mpr (by simpa only [mul_comm] using (le_of_not_ge big : r ≤ a))
    obtain ⟨k,hk,up,down⟩ := bracket hb hlt (div_pos hr hA) low
    have hi : r ≤ A*b^k := by simpa only [mul_comm] using (div_le_iff₀ hA).mp up
    have lo : c*b^k ≤ r := by
      have h := (le_div_iff₀ hA).mp down
      dsimp [c]
      linarith
    have bound : (b^s)^k ≤ (c^s)⁻¹*r^s := by
      apply (le_inv_mul_iff₀ cp).mpr
      rw [Real.rpow_pow_comm hb.le,← Real.mul_rpow hc.le (pow_nonneg hb.le _)]
      exact Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hb.le _)) lo hs.le
    exact (measureReal_mono (ball_subset_ball hi)).trans ((hL k hk y).trans
      (bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) rp)))

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.geometric_power
