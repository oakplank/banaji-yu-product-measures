import MovingPeakWindows
import PhysicalBandDecay
import OriginalBadPrefix

/-! Uniform cut identities and all eventual inequalities used in one local chart. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Thin Bands Chart Peaks Continue45
open scoped ENNReal Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C)

theorem macro_eight (N m : ℕ) : macroTime τ N (8*m)=(m:ℝ)*(8*(τ*N)) := by
  unfold macroTime; push_cast; ring

theorem macro_height (N m : ℕ) : cutHeight τ N (8*m)=physicalHeight (τ*N) m := by
  rw [cutHeight,macro_eight,physicalHeight]; congr 1; ring

theorem scheduled_swap (N m : ℕ) (i : Fin (k+1)) : cutSwap C τ hτ P N (8*m) i=
    thinTail (C i).sys (P i).rule (RealClock.cut (P i) ((m:ℝ)*(8*(τ*N)))) := by
  unfold cutSwap cutState
  rw [macro_start]
  change thinTail (C i).sys (P i).rule (cut (P i) (macroTime τ N (8*m)))=_
  rw [macro_eight]

theorem summable_geometric_exp (a : ℝ) {d : ℝ} (dp : 0<d) : Summable (fun m : ℕ => a*Real.exp (-d*m)) := by
  simpa only [mul_comm (-d)] using (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr dp)).mul_left a

theorem late_chart {d c K l floor W : ℝ} (dp : 0<d) (cp : 0<c) (lp : 0<l) (fp : 0<floor) :
    ∀ᶠ m : ℕ in atTop,physicalHeight d m*K^2≤ min l 1 ∧ W≤floor*middleStart d m/2 ∧ Real.exp (-c*((5*m:ℕ):ℝ))≤1/2 := by
  have h := (summable_geometric_exp (K^2) (show 0<8*d by positivity)).tendsto_atTop_zero
  have w := (summable_geometric_exp W (show 0<3*d by positivity)).tendsto_atTop_zero
  have z := (summable_geometric_exp 1 (show 0<5*c by positivity)).tendsto_atTop_zero
  filter_upwards [h.eventually (gt_mem_nhds (lt_min lp zero_lt_one)),w.eventually (gt_mem_nhds (half_pos fp)),
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with m hm wm zm
  constructor
  · simpa only [physicalHeight,neg_mul, mul_comm (K^2),neg_mul] using hm.le
  constructor
  · have hm' : W/middleStart d m≤floor/2 := by
      simpa only [middleStart,div_eq_mul_inv,← Real.exp_neg,neg_mul] using wm.le
    exact ((div_le_iff₀ (show 0< middleStart d m from Real.exp_pos _)).mp hm').trans_eq (by ring)
  · have same : -c*((5*m:ℕ):ℝ)= -(5*c)*m := by push_cast; ring
    simpa only [same,one_mul] using zm.le

theorem schedule_inner {d : ℝ} (dp : 0<d) (m : ℕ) :
    physicalHeight d m≤1/middleStart d m ∧ middleStart d m≤windowTop d m ∧ 1≤windowTop d m := by
  rw [physicalHeight,middleStart,windowTop,one_div,← Real.exp_neg,Real.exp_le_exp,Real.exp_le_exp,Real.one_le_exp_iff]
  have h := mul_nonneg dp.le (Nat.cast_nonneg m : (0:ℝ)≤ m)
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem rescaled_radius (d : ℝ) (m l : ℕ) : physicalHeight d m*(normalizedBand d m l)⁻¹=(outputBand d m l)⁻¹ := by
  rw [normalizedBand,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (show physicalHeight d m≠0 from (Real.exp_pos _).ne'),one_mul]

def chartBandConstant (d : ℝ) := 2*energyConstant*(1+4+36*(Real.exp ((dyadicBlock d:ℝ)*Real.log 2))^2)

theorem chartBandConstant_pos (d : ℝ) : 0<chartBandConstant d := by
  unfold chartBandConstant; have h := energyConstant_pos; positivity

theorem combined_peak_count {d s A K K₁ K₂ : ℝ} (ap : 0≤A) (kp : 0≤K) (p₁ : 0≤K₁) (_p₂ : 0≤K₂)
    (m : ℕ) (F G : Finset ℝ) (first : (F.card:ℝ)≤K₁*(windowTop d m)^(s/10)) (second : (G.card:ℝ)≤K₂*(windowTop d m)^(s/10)) :
    (F.card:ℝ)*G.card*K*(A/middleStart d m)^s≤(K₁*K₂*K*A^s)*Real.exp (-(2*s*d)*m) := by
  have tp := (Real.exp_pos (5*d*(m:ℝ))).le
  have hk : 0≤K₁*(windowTop d m)^(s/10) := mul_nonneg p₁ (Real.rpow_nonneg tp _)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul first second (Nat.cast_nonneg _) hk) kp)
    (Real.rpow_nonneg (div_nonneg ap (Real.exp_pos _).le) _)).trans_eq
  change (K₁*(windowTop d m)^(s/10))*(K₂*(windowTop d m)^(s/10))*K*(A/middleStart d m)^s=_
  rw [Real.div_rpow ap (show 0≤ middleStart d m from (Real.exp_pos _).le),windowTop,middleStart,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.log_exp]
  calc _ = (K₁*K₂*K*A^s)*((Real.exp (5*d*m*(s/10))*Real.exp (5*d*m*(s/10)))/Real.exp (3*d*m*s)) := by ring
       _ = _ := by rw [← Real.exp_add,← Real.exp_sub]; congr 2; ring

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.scheduled_swap
#print axioms BanajiYu.Signed.RealClock.late_chart
#print axioms BanajiYu.Signed.RealClock.combined_peak_count
