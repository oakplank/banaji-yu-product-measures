import ChartDirections

/-! Full entropy at an actual slope gives an open chart around it. Its
rational center and sampled power run through a fixed countable collection. -/
namespace BanajiYu.Chart
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix TailMass Stationary Components Signed.RealClock
open scoped BigOperators Topology
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0 < τ)

abbrev realDigit (e : Fin (k+1) → ℝ) := projected (shape C τ) (vectorDigit C τ) e
abbrev realProb (w : Paths C) := shapeLaw C τ (shape C τ w)
abbrev realEntropy (e : Fin (k+1) → ℝ) (N : ℕ) :=
  blockH (step C τ hτ.le) (realDigit C τ e) (realProb C τ) N (Real.exp (-τ))

theorem real_regular (e : Fin (k+1) → ℝ) :
    BlockRegular (step C τ hτ.le) (realDigit C τ e) (realProb C τ) (Real.exp (-τ)) :=
  phase_block_regular (step C τ hτ.le) (measurable_step C τ hτ.le) (shape C τ) (measurable_shape C τ)
    (shapeLaw C τ) (fun w v z => ∑ i,vectorDigit C τ w v z i*e i)
    (fun v z => univ.measurable_fun_sum fun i _ => (measurable_vectorDigit C τ v z i).mul_const _) _

theorem realDigit_bound (e : Fin (k+1) → ℝ) (w : Paths C) (z : Picks C τ (shape C τ w)) :
    |realDigit C τ e w z| ≤ digitBound C τ*∑ i,|e i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  exact sum_le_sum fun i _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_right (vectorDigit_bound C τ w _ z i) (abs_nonneg _))

include hτ in
theorem directionBound_nonneg : 0 ≤ directionBound C τ := div_nonneg (digitBound_nonneg C τ)
  (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)).le)

theorem original_rational_block {P : Measure (Paths C)} [IsProbabilityMeasure P] (e : Fin (k+1) → ℝ)
    (lim : ∃ R₀ > (0:ℝ),∀ rad ≥ R₀,Tendsto
      (fun j : ℕ => (observation P (projectedLaw C τ hτ e) rad j/j)/Real.log 2) atTop (𝓝 1))
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (cut cost : ℝ) :
    ∃ (v : Fin (k+1) → ℚ) (N : ℕ),N ≠ 0 ∧ cut < τ*N ∧
      (∑ i,|(v i:ℝ)-e i|) < Real.exp (-τ)^N/(2*(directionBound C τ+1)) ∧
      q*(τ*N)+cost < ∫ w,realEntropy C τ hτ (fun i => (v i:ℝ)) N w ∂P := by
  let b := Real.exp (-τ)
  let M := digitBound C τ*∑ i,|e i|
  have hM : 0 ≤ M := mul_nonneg (digitBound_nonneg ..) (sum_nonneg fun _ _ => abs_nonneg _)
  have hb : 0 < b := Real.exp_pos _
  obtain ⟨R₀,_,hR⟩ := lim
  let rad := max R₀ (M/(1-b))
  obtain ⟨N,hN,tall,high⟩ := high_physical_block (step C τ hτ.le) (realDigit C τ e) (realProb C τ) hτ hM
    (show M/(1-b) ≤ rad from le_max_right ..) (realDigit_bound C τ e) (real_regular C τ hτ e)
    (hR rad (le_max_left ..)) hq hq1 cut (cost+7)
  let L := directionBound C τ
  have hL : 0 ≤ L := directionBound_nonneg C τ hτ
  have pos : 0 < 2*(L+1) := by positivity
  obtain ⟨v,close⟩ := rational_direction e (div_pos (pow_pos hb N) pos)
  let v' := fun i => (v i:ℝ)
  have dist : L*(∑ i,|v' i-e i|) ≤ b^N := by
    have h := (lt_div_iff₀ pos).mp close
    have z := sum_nonneg (s := univ) (fun i _ => abs_nonneg (v' i-e i))
    change (∑ i,|v' i-e i|)*(2*(L+1)) < b^N at h
    nlinarith [mul_nonneg hL z]
  have stable (w : Paths C) : realEntropy C τ hτ e N w ≤ realEntropy C τ hτ v' N w+7 :=
    nearby_entropy (pow_pos hb N) _ _ _ (fun a => (block_direction_change C τ hτ v' e w N a).trans dist)
  have ig := block_integrable (real_regular C τ hτ v') N P
  have bound := integral_mono (block_integrable (real_regular C τ hτ e) N P) (ig.add (integrable_const (7:ℝ))) stable
  simp only [Pi.add_apply] at bound
  rw [integral_add ig (integrable_const (7:ℝ)),integral_const,probReal_univ,one_smul] at bound
  refine ⟨v,N,hN,tall,close,?_⟩
  change q*(τ*(N:ℝ))+(cost+7) < ∫ w,realEntropy C τ hτ e N w ∂P at high
  change (∫ w,realEntropy C τ hτ e N w ∂P) ≤ (∫ w,realEntropy C τ hτ v' N w ∂P)+7 at bound
  linarith

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.real_regular
#print axioms BanajiYu.Chart.original_rational_block
