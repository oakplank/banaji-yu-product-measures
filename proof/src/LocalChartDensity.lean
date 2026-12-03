import ChartBudget
import LocalGradientBox

/-! On one positive input rectangle, the true restricted logarithmic law is absolutely continuous. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Coding Thin Bands Chart Peaks Continue45
open scoped ENNReal Topology Convolution BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C)

abbrev scheduledMass (d θ : ℝ) (m : ℕ) := Real.exp (-(retainedRate θ*d)*((5*m:ℕ):ℝ))
abbrev scheduledCover (N : ℕ) (i : Fin (k+1)) (s θ W K dcoeff : ℝ) :=
  ∀ᶠ m : ℕ in atTop,∃ F : Finset ℝ,(F.card:ℝ)≤K*(windowTop (τ*N) m)^(s/10) ∧
    ∀ t : ℝ,|t|≤dcoeff*windowTop (τ*N) m →
      (windowTop (τ*N) m)^(-θ)<‖charFun (cutSwap C τ hτ P N (8*m) i) t‖ → ∃ x∈F,|t-x|≤W

theorem local_chart_density (geo : ∀ i,SwapGeometry (C i).sys n) (N : ℕ) [NeZero N]
    (a b : Fin (k+1) → ℝ) (A : Set (Fin (k+1) → ℝ)) {i z : Fin (k+1)} (ne : i≠z)
    {l D W Z θ s c Kf K₁ K₂ : ℝ} (lp : 0<l) (dp : 0<D) (wp : 0<W) (zp : 0<Z)
    (hp : 0<θ) (sp : 0<s) (cp : 0<c) (kf : 0≤Kf) (p₁ : 0≤K₁) (p₂ : 0≤K₂)
    (hd : 2*Real.log 2≤τ*N)
    (inside : ∀ y∈rectangle a b,∀ i,2*l≤y i ∧ y i≤D-1)
    (slopes : ∀ y∈rectangle a b,(fun i => initialScale (P i)*(y i)⁻¹)∈A)
    (win : ∀ᶠ m : ℕ in atTop,PhysicalWindow C τ hτ N P (8*m) (5*m) A c (scheduledMass (τ*N) θ m))
    (first : scheduledCover C τ hτ P N i s θ W K₁ (coordBudget C/l))
    (second : scheduledCover C τ hτ P N z s θ Z K₂ (coordBudget C/l))
    (frost : ∀ i t h,0<h → conditional (C i).sys (C i).q n (P i).rule (Metric.ball t h)≤ENNReal.ofReal (Kf*h^s)) :
    ((inputProducts C (pathStreams C P)).restrict (rectangle a b)).map sumLog≪volume := by
  let d := τ*N
  let K := coordBudget C
  let radius := prefixRadius K l D W Z
  have rp : 0<radius := by dsimp [radius,prefixRadius]; have kp := zero_lt_one.trans_le (coordBudget_one C); positivity
  let cap := K₁*K₂*Kf*radius^s
  have ca : 0≤cap := by dsimp [cap]; positivity
  let e := fun m : ℕ => gainAt k K l d θ c m+cap*Real.exp (-(2*s*d)*m)+faceCharge k K Kf s d m
  have pos : 0<d := by change 0<τ*N; linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have kp : 0<K := zero_lt_one.trans_le (coordBudget_one C)
  have floorp : 0<K⁻¹/D := div_pos (inv_pos.mpr kp) dp
  have sum : Summable e := ((gainAt_summable k K lp pos hp cp).add
    (summable_geometric_exp cap (show 0<2*s*d by positivity))).add (faceCharge_summable k K Kf pos sp)
  have ep (m) : 0≤e m := add_nonneg (add_nonneg (gainAt_nonneg k K d θ c m) (mul_nonneg ca (Real.exp_pos _).le))
    (faceCharge_nonneg k K s d kf m)
  apply dyadic_box_ac _ (dyadicBlock_bounds pos).1 e ep sum
  filter_upwards [late_chart (K := K) (W := W) pos cp lp floorp,win,first,second] with m late window f₁ f₂
  obtain ⟨F,countF,coversF⟩ := f₁
  obtain ⟨G,countG,coversG⟩ := f₂
  let j := 8*m
  let H := physicalHeight d m
  let V := middleStart d m
  let T := windowTop d m
  let v := T^(-θ)
  let M := scheduledMass d θ m
  let bad := badPrefixes C τ hτ P N j a b i z V T v
  have height : cutHeight τ N j=H := macro_height τ N m
  have sc := schedule_inner pos m
  have vp : 0<V := Real.exp_pos _
  have small : cutHeight τ N j*K^2≤ min l 1 := height ▸ late.1
  have rare := original_bad_prefix C τ hτ P N j geo ne a b lp dp wp.le zp.le vp inside small
    (height ▸ sc.1) late.2.1 F G coversF coversG (frost i)
  have mass : (cutPrefix C τ P N j).real bad≤cap*Real.exp (-(2*s*d)*m) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg ca (Real.exp_pos _).le) (rare.trans (ENNReal.ofReal_le_ofReal
      (combined_peak_count rp.le kf p₁ p₂ m F G countF countG)))
  intro l' block E mE
  let U := normalizedBand d m l'
  let r := (outputBand d m l')⁻¹
  have rp' : 0<r := by dsimp [r,outputBand]; positivity
  have up := (physical_schedule hd m l' block).1
  have actualScale : cutHeight τ N j*U⁻¹=r := (congrArg (fun x => x*U⁻¹) height).trans (rescaled_radius d m l')
  have budget : bandCost U V T v (2*M)≤costAt d θ m := by
    have rate : M=Real.exp (-(5*retainedRate θ)*(d*m)) := by dsimp [M,scheduledMass]; push_cast; congr 1; ring
    rw [rate]
    exact physical_band_decay hd m l' block
  have costp : 0≤costAt d θ m := mul_nonneg (chartBandConstant_pos d).le (Real.exp_pos _).le
  have each (u : addresses C τ P N j) (inc : u∈keptPrefix C τ P N j a b) (good : u∉bad)
      (B : Set ℝ) (mB : MeasurableSet B) :
      let η := (cutTail C τ hτ P N j).map (fun x => sumLog (place C τ P N j u x))
      (η ∗ centeredBox (r/2)).real B≤(η ∗ centeredBox r).real B+gainAt k K l d θ c m := by
    have step := nonlinear_prefix_gain C τ hτ P N j geo u lp (inside _ inc) small (5*m) A (slopes _ inc)
      window (Real.exp_pos _).le late.2.2 up vp sc.2.1
      (show 1/2≤T*(Real.exp (-τ)^N)^(5*m) by rw [show T*(Real.exp (-τ)^N)^(5*m)=1 from chart_frequency_scale N m]; norm_num)
      costp budget (outside_peak C τ hτ P N j inc good) mB
    let η := (cutTail C τ hτ P N j).map (fun x => sumLog (place C τ P N j u x))
    change (η ∗ centeredBox ((cutHeight τ N j*U⁻¹)/2)).real B≤(η ∗ centeredBox (cutHeight τ N j*U⁻¹)).real B+
      boxGain (linearBound k K l) (costAt d θ m) (Real.exp (-c*((5*m:ℕ):ℝ)))+
      3*tangentError k (cutHeight τ N j) K l/(2*(cutHeight τ N j*U⁻¹)) at step
    rw [actualScale,height] at step
    have tay := taylorCharge_le (K := K) (l := l) k m l' hd block
    apply step.trans
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl tay)
  have step := true_local_step C τ hτ P N j geo a b bad kf rp' (gainAt_nonneg k K d θ c m) frost each mE
  rw [height] at step
  exact step.trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl mass) le_rfl))

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.local_chart_density
