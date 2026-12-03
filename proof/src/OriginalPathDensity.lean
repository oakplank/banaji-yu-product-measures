import LocalChartDensity
import OriginalGradientWindows
import OriginalPhysicalPeaks

/-! On almost every original conditional input, select one positive box and sum its true nonlinear errors. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Coding Thin Bands Chart Peaks Continue45
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C)

theorem scheduled_cover_of_raw (N : ℕ) (i : Fin (k+1)) {s θ θ₀ W K D : ℝ} (hd : 0<τ*N) (ht : θ≤θ₀)
    (raw : ∀ d>(0:ℝ),∀ᶠ m : ℕ in atTop,∃ F : Finset ℝ,(F.card:ℝ)≤K*(windowTop d m)^(s/10) ∧ ∀ t,|t|≤D*windowTop d m →
      (windowTop d m)^(-θ₀)<‖charFun (thinTail (C i).sys (P i).rule (cut (P i) ((m:ℝ)*(8*d)))) t‖ → ∃ x∈F,|t-x|≤W) :
    scheduledCover C τ hτ P N i s θ W K D := by
  filter_upwards [raw (τ*N) hd] with m hm
  obtain ⟨F,count,all⟩ := hm
  refine ⟨F,count,?_⟩
  intro t cap peak
  rw [scheduled_swap] at peak
  exact all t cap ((Real.rpow_le_rpow_of_exponent_le (schedule_inner hd m).2.2 (neg_le_neg ht)).trans_lt peak)

theorem path_positive_log_null (geo : ∀ i,SwapGeometry (C i).sys n) {i z : Fin (k+1)} (ne : i≠z)
    (peaks : ∀ i,PhysicalPeaks (C i).sys (P i).rule)
    (thin : ∀ i,∃ (s : ℝ) (K : ℝ≥0),0<s ∧ ∀ t h,0<h →
      binaryLaw (amplitudes (C i).sys (P i).rule) (Metric.ball t h)≤ENNReal.ofReal ((K:ℝ)*h^s))
    (gradient : ∀ᵐ x ∂Measure.pi (inputAt C P),goodSlope C τ hτ P (fun i => initialScale (P i)*(x i)⁻¹))
    {E : Set ℝ} (mE : MeasurableSet E) (null : volume E=0) :
    inputProducts C (pathStreams C P) (positiveLogTest E)=0 := by
  have obs (i) : ∃ (s : ℝ) (K : ℝ≥0),0<s ∧ ∀ t h,0<h →
      inputAt C P i (Metric.ball t h)≤ENNReal.ofReal ((K:ℝ)*h^s) := by
    obtain ⟨s,K,hs,mass⟩ := thin i
    exact ⟨s,K,hs,conditional_interval (C i).sys (C i).q n (geo i) (P i).rule K mass⟩
  obtain ⟨s,Kf,sp,frost⟩ := common_interval_power (inputAt C P) obs
  have delta : 0<s/10 := by positivity
  obtain ⟨θ₁,W,h₁,wp,raw₁⟩ := moving_peak_windows (P i) (peaks i) delta
  obtain ⟨θ₂,Z,h₂,zp,raw₂⟩ := moving_peak_windows (P z) (peaks z) delta
  let θ := min θ₁ θ₂
  have hp : 0<θ := lt_min h₁ h₂
  have q := retainedRate_bounds hp
  apply positive_null_of_local_ac _ mE null
  filter_upwards [gradient] with x grad xpos
  let e := fun i => initialScale (P i)*(x i)⁻¹
  obtain ⟨N,r,c,Np,big,rp,cp,event⟩ := grad (retainedRate θ) q.1 q.2.1 10
  let nonzero : NeZero N := ⟨Np⟩
  obtain ⟨a,b,l,D,lp,dp,inc,box,slopes⟩ := gradient_rectangle x (fun i => initialScale (P i)) xpos rp
  have hd : 2*Real.log 2≤τ*N := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pos : 0<τ*N := by linarith
  have bound : 0<coordBudget C/l := div_pos (zero_lt_one.trans_le (coordBudget_one C)) lp
  obtain ⟨K₁,p₁,one⟩ := raw₁ (coordBudget C/l) bound
  obtain ⟨K₂,p₂,two⟩ := raw₂ (coordBudget C/l) bound
  have win : ∀ᶠ m : ℕ in atTop,PhysicalWindow C τ hτ N P (8*m) (5*m) (slopeBall e r) c (scheduledMass (τ*N) θ m) := by
    obtain ⟨start,hstart⟩ := eventually_atTop.mp event
    filter_upwards [eventually_ge_atTop start] with m hm
    exact hstart (8*m) (by omega) (5*m) (by omega)
  exact ⟨rectangle a b,rectangle_open a b,inc,local_chart_density C τ hτ P geo N a b (slopeBall e r) ne
    lp dp wp zp hp sp cp Kf.coe_nonneg p₁ p₂ hd box slopes win
    (scheduled_cover_of_raw C τ hτ P N i pos (min_le_left ..) one)
    (scheduled_cover_of_raw C τ hτ P N z pos (min_le_right ..) two) frost⟩

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.scheduled_cover_of_raw
#print axioms BanajiYu.Signed.RealClock.path_positive_log_null
