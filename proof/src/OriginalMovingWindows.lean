import OriginalRationalChart
import ChartFiniteInformation
import ChartAverages

/-! One full-measure set of original paths works for all rational charts.
Each late physical window gives a restriction of the thick words alone. -/
namespace BanajiYu.Chart
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix TailMass Stationary Components Signed.RealClock
open scoped BigOperators ENNReal Topology
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0 < τ)

abbrev windowStart (N : ℕ) (w : Paths C) (j i : ℕ) := (((step C τ hτ.le)^[N])^[j+i]) w
abbrev windowProb (N : ℕ) (w : Paths C) (j i : ℕ) :=
  blockP (step C τ hτ.le) (realProb C τ) N (windowStart C τ hτ N w j i)
abbrev windowDigit (e : Fin (k+1) → ℝ) (N : ℕ) (w : Paths C) (j i : ℕ) :=
  blockD (step C τ hτ.le) (realDigit C τ e) N (Real.exp (-τ)) (windowStart C τ hτ N w j i)

def PhysicalWindow (N : ℕ) (w : Paths C) (j len : ℕ) (A : Set (Fin (k+1) → ℝ)) (c mass : ℝ) : Prop :=
  let β := Real.exp (-τ)^N
  let p := windowProb C τ hτ N w j
  ∃ G,MeasurableSet G ∧ (digitMeasure p).real Gᶜ ≤ Real.exp (-c*(len:ℝ)) ∧
    ∀ e ∈ A,∀ y : ℝ,(digitMeasure p).real
      {z | |(∑' i : ℕ,β^i*windowDigit C τ hτ e N w j i (z i))-y| ≤ β^len ∧ z ∈ G} ≤ mass

theorem block_absolute (e : Fin (k+1) → ℝ) (w : Paths C) (N : ℕ) (z : SampleWord C τ hτ.le w N) :
    |blockD (step C τ hτ.le) (realDigit C τ e) N (Real.exp (-τ)) w z| ≤ directionBound C τ*∑ i,|e i| := by
  change |prefixValue (Real.exp (-τ)) (fun j => realDigit C τ e ((step C τ hτ.le)^[j] w)) N z| ≤ _
  rw [realDigit,projected_value,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_mul ..).le.trans
    (mul_le_mul_of_nonneg_right (coordinate_prefix_bound C τ hτ w N z i) (abs_nonneg _)))

def referenceChart (v : Fin (k+1) → ℚ) (M β : ℝ) : Set (Fin (k+1) → ℝ) :=
  {e | directionBound C τ*(∑ i,|e i|) ≤ M ∧ directionBound C τ*(∑ i,|e i-(v i:ℝ)|) ≤ β}

theorem original_moving_windows {P : Measure (Paths C)} [IsProbabilityMeasure P]
    (erg : ∀ m : ℕ,m ≠ 0 → Ergodic ((step C τ hτ.le)^[m]) P) :
    ∀ᵐ w ∂P,∀ (v : Fin (k+1) → ℚ) (N : ℕ),N ≠ 0 →
      ∀ (M : ℝ),0 ≤ M → ∀ (K : ℕ),M/(1-Real.exp (-τ)^N)+1 ≤ K → ∀ (s : ℝ),
      s+9 ≤ (∫ x,realEntropy C τ hτ (fun i => (v i:ℝ)) N x ∂P) →
      ∃ c > (0:ℝ),∀ᶠ j : ℕ in atTop,∀ len : ℕ,j ≤ 3*len →
        PhysicalWindow C τ hτ N w j len (referenceChart C τ v M (Real.exp (-τ)^N)) c
        (Real.exp (-s*len)*(2*(K:ℝ)+1)^len) := by
  let f := fun (v : Fin (k+1) → ℚ) => realEntropy C τ hτ (fun i => (v i:ℝ))
  have ig (v) (N : ℕ) : Integrable (f v N) P := block_integrable (real_regular C τ hτ _) N P
  filter_upwards [countable_moving_birkhoff erg f ig] with w good
  intro v N hN M hM K hK s high
  let b := Real.exp (-τ)
  let β := b^N
  let v' := fun i => (v i:ℝ)
  have hb : 0 < β := pow_pos (Real.exp_pos _) N
  have hlt : β < 1 := pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)) hN
  obtain ⟨B,hB,allB⟩ := finite_near_information (groupP N (shapeLaw C τ))
  refine ⟨1^2/(2*B^2),by positivity,?_⟩
  filter_upwards [good v N hN 1 zero_lt_one] with j late
  intro len size
  let p := windowProb C τ hτ N w j
  let d := windowDigit C τ hτ v' N w j
  have bounded (i a) : |nearInfo β 3 (d i) (p i) a| ≤ B :=
    allB (fun t : Fin N => shape C τ ((step C τ hτ.le)^[t.val] (windowStart C τ hτ N w j i))) β 3 (d i) a
  have stepMean (i : ℕ) : f v N (windowStart C τ hτ N w j i) ≤
      expected p (fun u => nearInfo β 3 (d u) (p u)) i+7 := by
    change binEntropy β (d i) (p i) ≤ (∫ a,nearInfo β 3 (d i) (p i) a ∂(p i).toMeasure)+7
    simpa only [Nat.cast_ofNat,show (2*(3:ℝ)+1)=7 by norm_num] using near_mean hb 3 (d i) (p i)
  have sumMean := sum_le_sum (s := range len) (fun i _ => stepMean i)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at sumMean
  have mean : (s+1)*(len:ℝ) ≤ ∑ i ∈ range len,expected p (fun u => nearInfo β 3 (d u) (p u)) i := by
    have low := late len size
    change (len:ℝ)*((∫ x,f v N x ∂P)-1) ≤ ∑ i ∈ range len,f v N (windowStart C τ hτ N w j i) at low
    change s+9 ≤ ∫ x,f v N x ∂P at high
    nlinarith only [sumMean,low,mul_le_mul_of_nonneg_right high (Nat.cast_nonneg len)]
  obtain ⟨G,mg,bad,mass⟩ := physical_chart_window (τ := s) hb hlt hM K hK d p hB zero_lt_one bounded len mean
  refine ⟨G,mg,bad,?_⟩
  intro e he y
  apply mass (windowDigit C τ hτ e N w j) _ _ y
  · exact fun i a => (block_absolute C τ hτ e _ N a).trans he.1
  · exact fun i a => (block_direction_change C τ hτ e v' _ N a).trans he.2

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.original_moving_windows
