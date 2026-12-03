import RealObservation
import ChartBlockLength

/-! The same rational coefficient center works for every starting phase
of a chosen physical block. The displacement bound does not depend on how
many original words finish during the block. -/
namespace BanajiYu.Chart
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix Stationary Components
open scoped BigOperators Topology
noncomputable section

theorem rational_direction {k : ℕ} (e : Fin (k+1) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Fin (k+1) → ℚ,(∑ i,|(v i:ℝ)-e i|) < δ := by
  let m : ℝ := k+1
  have hm : 0 < m := by dsimp [m]; positivity
  have each (i : Fin (k+1)) := exists_rat_btwn (lt_add_of_pos_right (e i) (div_pos hδ hm))
  choose v lo hi using each
  refine ⟨v,?_⟩
  calc
    _ < ∑ _i : Fin (k+1),δ/m := sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
      rw [abs_of_pos (sub_pos.mpr (lo i))]
      linarith [hi i]
    _ = δ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; dsimp [m]; field_simp

variable {k n : ℕ} (C : Fin (k+1) → Signed.RealClock.Coordinate n) (τ : ℝ) (hτ : 0 < τ)
open Signed.RealClock

def directionBound := digitBound C τ/(1-Real.exp (-τ))

theorem coordinate_prefix_bound (w : Paths C) (m : ℕ) (z : SampleWord C τ hτ.le w m) (i : Fin (k+1)) :
    |coordinatePrefix (step C τ hτ.le) (shape C τ) (vectorDigit C τ) (Real.exp (-τ)) w m z i| ≤ directionBound C τ := by
  let b := Real.exp (-τ)
  let L := directionBound C τ
  have hb : 0 < b := Real.exp_pos _
  have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  have pos := sub_pos.mpr hlt
  have nonneg : 0 ≤ L := div_nonneg (digitBound_nonneg C τ) pos.le
  let g := fun j : Fin m => vectorDigit C τ ((step C τ hτ.le)^[j.val] w) _ (z j) i
  have bound (j : Fin m) : |g j| ≤ L*(1-b) := by
    change |g j| ≤ digitBound C τ/(1-b)*(1-b)
    rw [div_mul_cancel₀ _ pos.ne']
    exact vectorDigit_bound C τ _ _ _ i
  exact (TailMass.finite_block_bound m hb g bound).trans (mul_le_of_le_one_right nonneg (by linarith [pow_nonneg hb.le m]))

theorem block_direction_change (e v : Fin (k+1) → ℝ) (w : Paths C) (m : ℕ) (z : SampleWord C τ hτ.le w m) :
    |blockD (step C τ hτ.le) (projected (shape C τ) (vectorDigit C τ) e) m (Real.exp (-τ)) w z-
      blockD (step C τ hτ.le) (projected (shape C τ) (vectorDigit C τ) v) m (Real.exp (-τ)) w z| ≤
      directionBound C τ*∑ i,|e i-v i| := by
  let T := step C τ hτ.le
  let r := shape C τ
  let d := vectorDigit C τ
  let b := Real.exp (-τ)
  change |prefixValue b (fun j => projected r d e (T^[j] w)) m z-prefixValue b (fun j => projected r d v (T^[j] w)) m z| ≤ _
  rw [projected_value,projected_value,← sum_sub_distrib,mul_sum]
  simp_rw [← mul_sub]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_mul ..).le.trans
    (mul_le_mul_of_nonneg_right (coordinate_prefix_bound C τ hτ w m z i) (abs_nonneg _)))

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.rational_direction
#print axioms BanajiYu.Chart.block_direction_change
