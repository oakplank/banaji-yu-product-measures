import StationaryObserved
import ChartStability

/-! A full entropy rate of the infinite stationary projected law yields a
physical block of arbitrarily large duration with nearly full digit entropy. -/
namespace BanajiYu.Chart
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix TailMass Components Stationary
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]
  (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

theorem log_mesh (j : ℕ) : Real.log (mesh j)= -(j:ℝ)*Real.log 2 := by
  simp only [mesh,Real.log_inv,Real.log_pow,neg_mul]

theorem high_physical_block {τ M rad : ℝ} (ht : 0 < τ) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-τ)) ≤ rad)
    (hd : ∀ w a,|d w a| ≤ M) (reg : BlockRegular T d p (Real.exp (-τ)))
    (lim : Tendsto (fun j : ℕ => (observation P (law T d p (Real.exp (-τ))) rad j/j)/Real.log 2) atTop (𝓝 1))
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (cut cost : ℝ) :
    ∃ N : ℕ,N ≠ 0 ∧ cut < τ*N ∧ q*(τ*N)+cost < ∫ w,blockH T d p N (Real.exp (-τ)) w ∂P := by
  let b := Real.exp (-τ)
  have hb : 0 < b := Real.exp_pos _
  have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hrad := (div_nonneg hM (sub_pos.mpr hlt).le).trans hr
  obtain ⟨l,hl⟩ := observation_cut hb hlt hrad
  obtain ⟨s,hs,hs1⟩ := exists_between hq1
  have lg := Real.log_pos one_lt_two
  have large := (tendsto_natCast_atTop_atTop.atTop_mul_const lg).eventually_gt_atTop cut
  have enough := (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (sub_pos.mpr hs) lg)).eventually_gt_atTop
    (q*l*Real.log 2+cost+Real.log 3)
  obtain ⟨j,hj,hlim,hcut,margin⟩ := ((eventually_gt_atTop (0:ℕ)).and ((lim.eventually_const_lt hs1).and
    (large.and enough))).exists
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨N,hN,upper,lower⟩ := hl j hj
  let nz : NeZero N := ⟨hN⟩
  have scale : b^N ≤ mesh j := (le_mul_of_one_le_left (pow_pos hb N).le (by linarith : 1 ≤ rad+1)).trans upper
  have a := Real.log_le_log (pow_pos hb N) scale
  have z := Real.log_le_log (show 0 < mesh (j+l) by unfold mesh; positivity) lower
  have powlog : Real.log (b^N)= -(τ*(N:ℝ)) := by rw [Real.log_pow]; dsimp [b]; rw [Real.log_exp]; ring
  rw [powlog,log_mesh] at a
  rw [powlog,log_mesh,Nat.cast_add] at z
  have right : τ*N ≤ ((j:ℝ)+l)*Real.log 2 := by linarith
  refine ⟨N,hN,by change cut < j*Real.log 2 at hcut; linarith,?_⟩
  have obs := observe_block T d p N hb hlt hM hr hd reg.kernel (block_integrable reg N P) j upper
  change observation P (law T d p b) rad j ≤ (∫ w,blockH T d p N b w ∂P)+Real.log 3 at obs
  change s < (observation P (law T d p b) rad j/j)/Real.log 2 at hlim
  have mean := (lt_div_iff₀ jp).mp ((lt_div_iff₀ lg).mp hlim)
  change q*l*Real.log 2+cost+Real.log 3 < (j:ℝ)*((s-q)*Real.log 2) at margin
  change q*(τ*N)+cost < ∫ w,blockH T d p N b w ∂P
  nlinarith only [obs,mean,margin,mul_le_mul_of_nonneg_left right hq]

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.high_physical_block

