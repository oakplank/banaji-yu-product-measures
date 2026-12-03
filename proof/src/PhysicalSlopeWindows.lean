import OriginalMovingWindows

/-! Each actual slope with full entropy lies inside an open chart on the
same typical path. At scale β^len, the good thick law has mass at most
(β^len)^q, for any prescribed q below one. -/
namespace BanajiYu.Chart
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix TailMass Stationary Components Signed.RealClock
open scoped BigOperators ENNReal Topology
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0 < τ)

def slopeBall (e : Fin (k+1) → ℝ) (r : ℝ) : Set (Fin (k+1) → ℝ) := {z | (∑ i,|z i-e i|) < r}

include hτ in
theorem chart_contains (v : Fin (k+1) → ℚ) (e : Fin (k+1) → ℝ) {β : ℝ} (hb : 0 < β) (h1 : β ≤ 1)
    (close : (∑ i,|(v i:ℝ)-e i|) < β/(2*(directionBound C τ+1))) :
    slopeBall e (β/(2*(directionBound C τ+1))) ⊆ referenceChart C τ v (directionBound C τ*((∑ i,|e i|)+1)) β := by
  let L := directionBound C τ
  have hL : 0 ≤ L := directionBound_nonneg C τ hτ
  let r := β/(2*(L+1))
  have den : 0 < 2*(L+1) := by positivity
  have hr : 0 < r := div_pos hb den
  have bound : r*(2*(L+1))=β := div_mul_cancel₀ _ den.ne'
  have r1 : r ≤ 1 := by nlinarith [mul_nonneg hr.le hL]
  intro z hz
  have hz' : (∑ i,|z i-e i|) < r := hz
  have zv : (∑ i,|z i-(v i:ℝ)|) ≤ (∑ i,|z i-e i|)+(∑ i,|(v i:ℝ)-e i|) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by simpa only [abs_sub_comm (e i) (v i:ℝ)] using abs_sub_le (z i) (e i) (v i:ℝ)
  have normz : (∑ i,|z i|) ≤ (∑ i,|z i-e i|)+∑ i,|e i| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by simpa only [sub_zero] using abs_sub_le (z i) (e i) 0
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) hL,?_⟩
  change (∑ i,|(v i:ℝ)-e i|) < r at close
  have dz : (∑ i,|z i-(v i:ℝ)|) ≤ 2*r := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left dz hL,bound,hr.le]

theorem physical_slope_windows {P : Measure (Paths C)} [IsProbabilityMeasure P]
    (erg : ∀ m : ℕ,m ≠ 0 → Ergodic ((step C τ hτ.le)^[m]) P) :
    ∀ᵐ w ∂P,∀ (e : Fin (k+1) → ℝ),
      (∃ R₀ > (0:ℝ),∀ rad ≥ R₀,Tendsto
        (fun j : ℕ => (observation P (projectedLaw C τ hτ e) rad j/j)/Real.log 2) atTop (𝓝 1)) →
      ∀ (q : ℝ),0 ≤ q → q < 1 → ∀ cut : ℝ,∃ (N : ℕ) (r c : ℝ),
        N ≠ 0 ∧ cut < τ*N ∧ 0 < r ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop,∀ len : ℕ,j ≤ 3*len →
          PhysicalWindow C τ hτ N w j len (slopeBall e r) c (Real.exp (-(q*(τ*N))*len)) := by
  filter_upwards [original_moving_windows C τ hτ erg] with w all
  intro e rate q hq hq1 cut
  let b := Real.exp (-τ)
  let L := directionBound C τ
  let M := L*((∑ i,|e i|)+1)
  have hL : 0 ≤ L := directionBound_nonneg C τ hτ
  have hM : 0 ≤ M := mul_nonneg hL (by positivity)
  have hb : 0 < b := Real.exp_pos _
  have lt1 : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  let K := ⌈M/(1-b)+1⌉₊
  let V := 2*(K:ℝ)+1
  have hp : 0 < V := by dsimp [V]; positivity
  obtain ⟨v,N,hN,tall,close,high⟩ := original_rational_block C τ hτ e rate hq hq1 cut (Real.log V+9)
  let β := b^N
  have bp : 0 < β := pow_pos hb _
  have b1 : β ≤ b := by simpa only [pow_one] using pow_le_pow_of_le_one hb.le lt1.le (show 1 ≤ N by omega)
  have hK : M/(1-β)+1 ≤ K := by
    have d := div_le_div_of_nonneg_left hM (sub_pos.mpr lt1) (sub_le_sub_left b1 1)
    exact (show M/(1-β)+1 ≤ M/(1-b)+1 by linarith).trans (Nat.le_ceil _)
  let r := β/(2*(L+1))
  let s := q*(τ*N)+Real.log V
  have hh : s+9 ≤ ∫ x,realEntropy C τ hτ (fun i => (v i:ℝ)) N x ∂P := by dsimp [s]; linarith
  obtain ⟨c,hc,good⟩ := all v N hN M hM K hK s hh
  refine ⟨N,r,c,hN,tall,div_pos bp (by positivity),hc,?_⟩
  filter_upwards [good] with j hj
  intro len size
  obtain ⟨G,mg,bad,mass⟩ := hj len size
  refine ⟨G,mg,bad,?_⟩
  intro z hz y
  have hit := mass z (chart_contains C τ hτ v e bp (b1.trans lt1.le) close hz) y
  apply hit.trans_eq
  change Real.exp (-s*len)*V^len=_
  have powV : V^len=Real.exp ((len:ℝ)*Real.log V) := by rw [Real.exp_nat_mul,Real.exp_log hp]
  rw [powV,← Real.exp_add]
  congr 1
  dsimp [s]
  ring

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.physical_slope_windows
