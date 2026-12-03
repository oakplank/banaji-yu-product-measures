import BoxLimitAC
import DyadicPhysicalSchedule
import Mathlib.Analysis.SpecificLimits.Basic

/-! A fixed block of consecutive dyadic comparisons can be summed before shrinking the output box. -/
namespace BanajiYu.Signed.Bands
open Set Finset Filter MeasureTheory Continue45
open scoped ENNReal Convolution Topology
noncomputable section

theorem dyadic_box_ac (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℕ} (bp : 0<B)
    (e : ℕ → ℝ) (ep : ∀ m,0≤e m) (summ : Summable e)
    (step : ∀ᶠ m : ℕ in atTop,∀ l<B,∀ E,MeasurableSet E →
      let r := ((2:ℝ)^(B*m+l))⁻¹
      (μ ∗ centeredBox (r/2)).real E≤(μ ∗ centeredBox r).real E+e m) : μ≪volume := by
  obtain ⟨start,st⟩ := eventually_atTop.mp step
  let rad := fun m l : ℕ => ((2:ℝ)^(B*m+l))⁻¹
  let r := fun j : ℕ => rad (j+start) 0
  let v := fun j : ℕ => (B:ℝ)*e (j+start)
  have sr : Summable v := (summ.comp_injective (fun _ _ eq => Nat.add_right_cancel eq)).mul_left (B:ℝ)
  have positive (j) : 0<r j := by dsimp [r,rad]; positivity
  have times : Tendsto (fun j : ℕ => B*(j+start)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with j hj
    exact hj.trans ((Nat.le_add_right j start).trans (Nat.le_mul_of_pos_left _ bp))
  have shrink : Tendsto r atTop (𝓝 0) := by
    simpa only [r,rad,Nat.add_zero,inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num)).comp times
  apply ac_of_summable_boxes μ r positive shrink (fun n => ENNReal.ofReal (v n)) sr.tsum_ofReal_ne_top
  intro j E mE
  let m := j+start
  have access := st m (Nat.le_add_left start j)
  have add (l : ℕ) : rad m (l+1)=rad m l/2 := by
    dsimp [rad]
    rw [← Nat.add_assoc,pow_succ,mul_inv_rev]
    ring
  have reach (l : ℕ) (hl : l≤B) : (μ ∗ centeredBox (rad m l)).real E≤(μ ∗ centeredBox (rad m 0)).real E+(l:ℝ)*e m := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [add]
      have small := access l (Nat.lt_of_succ_le hl) E mE
      have big := ih (Nat.le_of_succ_le hl)
      change (μ ∗ centeredBox (rad m l/2)).real E≤(μ ∗ centeredBox (rad m l)).real E+e m at small
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith
  have endrad : rad m B=r (j+1) := by
    dsimp [rad,r,m]; congr 2; ring
  have h := reach B le_rfl
  rw [endrad] at h
  change (μ ∗ centeredBox (r (j+1))).real E≤(μ ∗ centeredBox (r j)).real E+v j at h
  have pos0 := centeredBox_probability (positive j)
  have pos1 := centeredBox_probability (positive (j+1))
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add measureReal_nonneg (mul_nonneg (Nat.cast_nonneg B) (ep _)),ofReal_measureReal,ofReal_measureReal] at h'
  exact h'

end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.dyadic_box_ac
