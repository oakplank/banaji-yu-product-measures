import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Pass from small-ball bounds on a geometric sequence to nullity of every
set below the exponent. The radius-zero case is proved by a limit. -/
namespace BanajiYu.TailMass
open Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology MeasureTheory
noncomputable section

private lemma bracket_depth {b r : ℝ} {L : ℕ} (hb : 0 < b) (hlt : b < 1)
    (hr : 0 < r) (hle : r ≤ b^L) :
    ∃ k : ℕ, L ≤ k ∧ r ≤ b^k ∧ b*b^k ≤ r := by
  classical
  have ex := exists_pow_lt_of_lt_one hr hlt
  let N := Nat.find ex
  have hn : b^N < r := Nat.find_spec ex
  have above : L < N := by
    by_contra! h
    exact (not_lt_of_ge (hle.trans (pow_le_pow_of_le_one hb.le hlt.le h))) hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  refine ⟨k,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min ex (show k < N by omega))
  · rw [hk,pow_succ,mul_comm] at hn
    exact hn.le

/-- A uniform estimate on late geometric radii suffices for all Borel sets.
In fact this conclusion also holds for sets without a measurability assumption. -/
theorem null_of_geometric_balls (ν : Measure ℝ) [IsFiniteMeasure ν] {b : ℝ} (hb : 0 < b)
    (hlt : b < 1) (L : ℕ) (s : ℝ≥0) (hs : 0 < s)
    (ball : ∀ k ≥ L, ∀ x : ℝ, ν.real (closedBall x (b^k)) ≤ (b^(s:ℝ))^k)
    {E : Set ℝ} (low : dimH E < (s:ℝ≥0∞)) : ν E = 0 := by
  let c := b^(s:ℝ)
  have cp : 0 < c := Real.rpow_pos_of_pos hb _
  have cl : c < 1 := Real.rpow_lt_one hb.le hlt (by exact_mod_cast hs)
  let a := ENNReal.ofReal c
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr cp).ne'
  have dom : a • ν ≤ Measure.hausdorffMeasure (s:ℝ) := by
    apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (b^L)) (ENNReal.ofReal_pos.mpr (pow_pos hb L))
    intro U hU
    rcases U.eq_empty_or_nonempty with emp | ⟨x,hx⟩
    · simp [emp]
    have fin : ediam U ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
    have hdiam : diam U ≤ b^L := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hU).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg hb.le L))
    have atScale (k) (hk : L ≤ k) (hr : diam U ≤ b^k) : ν.real U ≤ c^k :=
      (measureReal_mono (fun y hy => Metric.mem_closedBall.mpr
        ((dist_le_diam_of_mem' fin hy hx).trans hr))).trans (ball k hk x)
    have bound : c*ν.real U ≤ (diam U)^(s:ℝ) := by
      rcases eq_or_lt_of_le (diam_nonneg (s := U)) with zero | pos
      · have z : ν.real U ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
          (tendsto_pow_atTop_nhds_zero_of_lt_one cp.le cl) (by
            filter_upwards [eventually_ge_atTop L] with k hk
            exact atScale k hk (zero ▸ pow_nonneg hb.le k))
        rw [← zero,Real.zero_rpow (by exact_mod_cast hs.ne'),le_antisymm z measureReal_nonneg,mul_zero]
      · obtain ⟨k,hk,lo,up⟩ := bracket_depth hb hlt pos hdiam
        calc
          c*ν.real U ≤ c*c^k := mul_le_mul_of_nonneg_left (atScale k hk lo) cp.le
          _ = (b*b^k)^(s:ℝ) := by rw [Real.mul_rpow hb.le (pow_nonneg hb.le _),← Real.rpow_pow_comm hb.le]
          _ ≤ (diam U)^(s:ℝ) := Real.rpow_le_rpow (mul_nonneg hb.le (pow_nonneg hb.le k)) up s.coe_nonneg
    have equiv : ENNReal.ofReal (diam U) = ediam U := ENNReal.ofReal_toReal fin
    rw [Measure.smul_apply,smul_eq_mul,← equiv,ENNReal.ofReal_rpow_of_nonneg diam_nonneg s.coe_nonneg]
    have h := ENNReal.ofReal_le_ofReal bound
    rw [ENNReal.ofReal_mul cp.le,ofReal_measureReal (measure_ne_top ν U)] at h
    exact h
  have z := dom E
  rw [hausdorffMeasure_of_dimH_lt low,Measure.smul_apply,smul_eq_mul,le_zero_iff] at z
  exact (mul_eq_zero.mp z).resolve_left ha

end
end BanajiYu.TailMass

#print axioms BanajiYu.TailMass.null_of_geometric_balls
