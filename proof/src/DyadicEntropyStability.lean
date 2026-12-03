import ConstantStride
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Entropy of real samples that move by at most one mesh interval.
All logarithms are natural. The estimates allow arbitrary dependence. -/

open Finset MeasureTheory
open scoped BigOperators
open scoped Topology

namespace BanajiYu.DyadicEntropy

/-- The tangent bound for the entropy of one cell, valid also at mass zero. -/
private lemma negMulLog_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    Real.negMulLog x ≤ -x * Real.log t + t - x := by
  have he : t * (x / t) = x := by field_simp
  have h := mul_le_mul_of_nonneg_left
    (Real.negMulLog_le_one_sub_self (div_nonneg hx ht.le)) ht.le
  calc
    Real.negMulLog x = (x / t) * Real.negMulLog t + t * Real.negMulLog (x / t) := by
      rw [← Real.negMulLog_mul, he]
    _ ≤ (x / t) * Real.negMulLog t + t * (1 - x / t) := by linarith
    _ = -x * Real.log t + t - x := by
      rw [Real.negMulLog_def]
      field_simp
      ring

/-- Refining a cell of mass `s` into at most `k` pieces costs at most
`s * log k` in entropy. Some of the pieces may have zero mass. -/
private lemma entropy_refine {ι : Type*} (J : Finset ι) (p : ι → ℝ)
    (hp : ∀ j ∈ J, 0 ≤ p j) (k : ℕ) (hk : 0 < k) (hc : J.card ≤ k) :
    (∑ j ∈ J, Real.negMulLog (p j)) ≤ Real.negMulLog (∑ j ∈ J, p j) +
      (∑ j ∈ J, p j) * Real.log k := by
  let s := ∑ j ∈ J, p j
  change _ ≤ Real.negMulLog s + s * Real.log k
  have hs : 0 ≤ s := sum_nonneg hp
  by_cases hpos : 0 < s
  · have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have ht : 0 < s / k := div_pos hpos hk'
    have hsum := sum_le_sum (s := J) (fun j hj => negMulLog_tangent (hp j hj) ht)
    have hcard : (J.card : ℝ) * (s / k) ≤ s := calc
      _ ≤ (k : ℝ) * (s / k) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ht.le
      _ = s := by field_simp
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_neg_distrib,
      sum_const, nsmul_eq_mul] at hsum
    change _ ≤ -s * Real.log (s / k) + (J.card : ℝ) * (s / k) - s at hsum
    rw [Real.log_div hpos.ne' hk'.ne'] at hsum
    change (∑ j ∈ J, Real.negMulLog (p j)) ≤ -s * Real.log s + s * Real.log k
    linarith
  · have hs0 := le_antisymm (le_of_not_gt hpos) hs
    have hzero (j) (hj : j ∈ J) : p j = 0 :=
      le_antisymm ((single_le_sum hp hj).trans hs0.le) (hp j hj)
    have hz : (∑ j ∈ J, Real.negMulLog (p j)) = 0 :=
      sum_eq_zero (fun j hj => by simp [hzero j hj])
    simp [hs0, hz]

/-- Merging cells can only decrease entropy. -/
private lemma entropy_merge {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) :
    Real.negMulLog (∑ i ∈ I, p i) ≤ ∑ i ∈ I, Real.negMulLog (p i) := by
  let s := ∑ i ∈ I, p i
  calc
    _ = ∑ i ∈ I, -(p i) * Real.log s := by
      rw [← sum_mul, sum_neg_distrib]; rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      by_cases h : p i = 0
      · simp [h]
      · have hpos := lt_of_le_of_ne (hp i hi) (Ne.symm h)
        exact mul_le_mul_of_nonpos_left (Real.log_le_log hpos (single_le_sum hp hi))
          (neg_nonpos.mpr (hp i hi))

/-- Each row can split its mass between its own integer cell and the
two adjacent cells. The column entropy can exceed the row entropy by at
most log 3. The two finite ranges need not coincide. -/
theorem entropy_le_of_adjacent {I J : Finset ℤ} (p : ℤ → ℤ → ℝ)
    (hp : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ p i j)
    (htotal : (∑ i ∈ I, ∑ j ∈ J, p i j) = 1)
    (hband : ∀ i ∈ I, ∀ j ∈ J, p i j ≠ 0 → i - 1 ≤ j ∧ j ≤ i + 1) :
    (∑ j ∈ J, Real.negMulLog (∑ i ∈ I, p i j)) ≤
        (∑ i ∈ I, Real.negMulLog (∑ j ∈ J, p i j)) + Real.log 3 := by
  classical
  have row (i : ℤ) (hi : i ∈ I) :
      (∑ j ∈ J, Real.negMulLog (p i j)) ≤
        Real.negMulLog (∑ j ∈ J, p i j) + (∑ j ∈ J, p i j) * Real.log 3 := by
    let N := J.filter fun j => j ∈ Icc (i - 1) (i + 1)
    have hNJ : N ⊆ J := filter_subset _ _
    have hncard : N.card ≤ 3 := calc
      _ ≤ (Icc (i - 1) (i + 1)).card :=
        card_le_card (fun j hj => (mem_filter.mp hj).2)
      _ = 3 := by rw [Int.card_Icc]; omega
    have hout (j : ℤ) (hj : j ∈ J) (hj' : j ∉ N) : p i j = 0 := by
      by_contra h
      exact hj' (mem_filter.mpr ⟨hj, mem_Icc.mpr (hband i hi j hj h)⟩)
    have rMass : (∑ j ∈ N, p i j) = ∑ j ∈ J, p i j := sum_subset hNJ hout
    have rEnt : (∑ j ∈ N, Real.negMulLog (p i j)) = ∑ j ∈ J, Real.negMulLog (p i j) :=
      sum_subset hNJ (fun j hj hn => by simp [hout j hj hn])
    simpa only [rEnt, rMass, Nat.cast_ofNat] using
      entropy_refine N (p i) (fun j hj => hp i hi j (hNJ hj)) 3 (by decide) hncard
  calc
    _ ≤ ∑ j ∈ J, ∑ i ∈ I, Real.negMulLog (p i j) :=
      sum_le_sum (fun j hj => entropy_merge I (fun i => p i j) (fun i hi => hp i hi j hj))
    _ = ∑ i ∈ I, ∑ j ∈ J, Real.negMulLog (p i j) := sum_comm
    _ ≤ ∑ i ∈ I, (Real.negMulLog (∑ j ∈ J, p i j) + (∑ j ∈ J, p i j) * Real.log 3) :=
      sum_le_sum row
    _ = _ := by rw [sum_add_distrib, ← sum_mul, htotal, one_mul]

/-- Sum the masses over all possible values of a finite-range integer
random variable inside a fixed event. The range hypothesis is almost sure. -/
private lemma sum_cells_on {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℤ} (hf : Measurable f) (I : Finset ℤ)
    (hI : ∀ᵐ ω ∂μ, f ω ∈ I) (A : Set Ω) :
    (∑ i ∈ I, μ.real ((f ⁻¹' {i}) ∩ A)) = μ.real A := by
  have hsingle (i : ℤ) := hf (measurableSet_singleton i)
  calc
    _ = ∑ i ∈ I, (μ.restrict A).real (f ⁻¹' {i}) :=
      sum_congr rfl fun i _ => (measureReal_restrict_apply (hsingle i)).symm
    _ = (μ.restrict A).real (f ⁻¹' (I : Set ℤ)) :=
      sum_measureReal_preimage_singleton I (fun i _ => hsingle i)
    _ = μ.real ((f ⁻¹' (I : Set ℤ)) ∩ A) :=
      measureReal_restrict_apply (hf I.finite_toSet.measurableSet)
    _ = _ := by
      apply measureReal_congr
      filter_upwards [hI] with ω hω
      apply propext
      change (f ω ∈ I ∧ ω ∈ A) ↔ ω ∈ A
      exact and_iff_right hω

private lemma integer_entropy_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℤ} (hX : Measurable X) (hY : Measurable Y)
    {I J : Finset ℤ} (hI : ∀ᵐ ω ∂μ, X ω ∈ I) (hJ : ∀ᵐ ω ∂μ, Y ω ∈ J)
    (hnear : ∀ᵐ ω ∂μ, X ω - 1 ≤ Y ω ∧ Y ω ≤ X ω + 1) :
    (∑ j ∈ J, Real.negMulLog (μ.real (Y ⁻¹' {j}))) ≤
    (∑ i ∈ I, Real.negMulLog (μ.real (X ⁻¹' {i}))) + Real.log 3 := by
  let p (i j : ℤ) := μ.real ((Y ⁻¹' {j}) ∩ (X ⁻¹' {i}))
  have row (i : ℤ) : (∑ j ∈ J, p i j) = μ.real (X ⁻¹' {i}) :=
    sum_cells_on μ hY J hJ _
  have col (j : ℤ) : (∑ i ∈ I, p i j) = μ.real (Y ⁻¹' {j}) := by
    simpa only [p, Set.inter_comm (X ⁻¹' _) (Y ⁻¹' _)] using
      sum_cells_on μ hX I hI (Y ⁻¹' {j})
  have total : (∑ i ∈ I, ∑ j ∈ J, p i j) = 1 := by
    simp_rw [row]
    simpa using sum_cells_on μ hX I hI Set.univ
  have band (i j : ℤ) (hn : p i j ≠ 0) : i - 1 ≤ j ∧ j ≤ i + 1 := by
    by_contra hb
    apply hn
    calc
      p i j = μ.real ∅ := by
        apply measureReal_congr
        filter_upwards [hnear] with ω hω
        apply propext
        change (Y ω = j ∧ X ω = i) ↔ False
        rw [iff_false]
        rintro ⟨hy, hx⟩
        exact hb (by simpa only [hx, hy] using hω)
      _ = 0 := by simp
  simpa only [row, col] using
    entropy_le_of_adjacent p (fun _ _ _ _ => measureReal_nonneg) total
      (fun i _ j _ hn => band i j hn)

/-- The Shannon entropy (nats) of the distribution of the integer mesh cell.
The finite sum covers all cells in the indicated bounded interval. -/
noncomputable def meshEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h B : ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ i ∈ Icc ⌊-B / h⌋ ⌊B / h⌋, Real.negMulLog (μ.real ((fun ω => ⌊X ω / h⌋) ⁻¹' {i}))

/-- Bounded measurable real samples on any probability space differ in
mesh entropy by at most log 3 when their displacement is at most one cell. -/
theorem meshEntropy_stability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h B : ℝ} (hh : 0 < h) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hy : ∀ᵐ ω ∂μ, |Y ω| ≤ B)
    (hmove : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ h) :
    |meshEntropy μ h B X - meshEntropy μ h B Y| ≤ Real.log 3 := by
  let I := Icc ⌊-B / h⌋ ⌊B / h⌋
  let f (ω : Ω) : ℤ := ⌊X ω / h⌋
  let g (ω : Ω) : ℤ := ⌊Y ω / h⌋
  have hf : Measurable f := (hX.div_const h).floor
  have hg : Measurable g := (hY.div_const h).floor
  have cell_mem {x : ℝ} (hb : |x| ≤ B) : ⌊x / h⌋ ∈ I :=
    mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).2 hh.le)⟩
  have near {x y : ℝ} (he : |x-y| ≤ h) : ⌊x / h⌋ - 1 ≤ ⌊y / h⌋ ∧ ⌊y / h⌋ ≤ ⌊x / h⌋ + 1 := by
    have hab := abs_le.mp he
    have lower : x / h - 1 ≤ y / h := by
      apply (le_div_iff₀ hh).mpr
      rw [sub_mul, div_mul_cancel₀ _ hh.ne', one_mul]
      linarith
    have upper : y / h ≤ x / h + 1 := by
      apply (div_le_iff₀ hh).mpr
      rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
      linarith
    exact ⟨by simpa only [Int.floor_sub_one] using Int.floor_mono lower,
      by simpa only [Int.floor_add_one] using Int.floor_mono upper⟩
  have hI : ∀ᵐ ω ∂μ, f ω ∈ I := hx.mono (fun _ hω => cell_mem hω)
  have hJ : ∀ᵐ ω ∂μ, g ω ∈ I := hy.mono (fun _ hω => cell_mem hω)
  have xy := integer_entropy_le μ hf hg hI hJ (hmove.mono (fun _ hω => near hω))
  have yx := integer_entropy_le μ hg hf hJ hI
    (hmove.mono (fun ω hω => near (by rwa [abs_sub_comm] : |Y ω - X ω| ≤ h)))
  change meshEntropy μ h B Y ≤ meshEntropy μ h B X + Real.log 3 at xy
  change meshEntropy μ h B X ≤ meshEntropy μ h B Y + Real.log 3 at yx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The entropy cost of replacing a sample by a nearby sample vanishes
after division by depth. The sample and mesh may both change with depth. -/
theorem meshEntropy_rate_of_close {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {B α : ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hx : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ B) (hy : ∀ᵐ ω ∂μ, |Y ω| ≤ B)
    (hmove : ∀ n, ∀ᵐ ω ∂μ, |X n ω - Y ω| ≤ h n)
    (hfull : Filter.Tendsto (fun n : ℕ => meshEntropy μ (h n) B Y / n)
      Filter.atTop (𝓝 α)) :
    Filter.Tendsto (fun n : ℕ => meshEntropy μ (h n) B (X n) / n)
      Filter.atTop (𝓝 α) := by
  have hdiff : Filter.Tendsto
      (fun n : ℕ => (meshEntropy μ (h n) B (X n) - meshEntropy μ (h n) B Y) / n)
      Filter.atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => Real.log 3 / n) _ (tendsto_const_div_atTop_nhds_zero_nat _)
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right
      (meshEntropy_stability μ (hh n) (hX n) hY (hx n) hy (hmove n)) (Nat.cast_nonneg n)
  simpa only [sub_div, sub_add_cancel, zero_add] using hdiff.add hfull

/-- The infinite scalar code and its first m digits are at most one
contracted tail radius apart. Digits may have either sign. -/
theorem scalar_tail_bounds {b M : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hM : 0 ≤ M)
    (u : ℕ → ℝ) (hu : ∀ j, |u j| ≤ M) (m : ℕ) :
    |∑' j : ℕ, b^j * u j| ≤ M / (1-b) ∧
    |∑ j ∈ range m, b^j * u j| ≤ M / (1-b) ∧
    |(∑' j : ℕ, b^j * u j) - ∑ j ∈ range m, b^j * u j| ≤ (M / (1-b)) * b^m := by
  have major := (summable_geometric_of_lt_one hb hb').mul_right M
  have limit : (∑' j : ℕ, b^j * M) = M / (1-b) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hb hb', div_eq_inv_mul]
  have bounds (v : ℕ → ℝ) (hv : ∀ j, |v j| ≤ M) :
      Summable (fun j : ℕ => b^j * v j) ∧
      |∑' j : ℕ, b^j * v j| ≤ M / (1-b) := by
    have hdom (j : ℕ) : ‖b ^ j * v j‖ ≤ b ^ j * M := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb j)]
      exact mul_le_mul_of_nonneg_left (hv j) (pow_nonneg hb j)
    have hs := Summable.of_nonneg_of_le (fun j : ℕ => norm_nonneg (b^j * v j)) hdom major
    exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hdom major).trans_eq limit)⟩
  obtain ⟨hs, hsum⟩ := bounds u hu
  refine ⟨hsum, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ range m, |b ^ j * u j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range m, b ^ j * M := by
        apply sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (pow_nonneg hb j)]
        exact mul_le_mul_of_nonneg_left (hu j) (pow_nonneg hb j)
      _ ≤ ∑' j : ℕ, b ^ j * M := major.sum_le_tsum _ (fun j _ => mul_nonneg (pow_nonneg hb j) hM)
      _ = _ := limit
  · have exact_tail := hs.sum_add_tsum_nat_add m
    have heq : (∑' j : ℕ, b ^ (j+m) * u (j+m)) = b^m * ∑' j : ℕ, b^j * u (j+m) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      rw [pow_add]
      ring
    have hsub : (∑' j : ℕ, b^j * u j) - ∑ j ∈ range m, b^j * u j =
        b^m * ∑' j : ℕ, b^j * u (j+m) := by linarith [heq]
    rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg hb m), mul_comm (M / (1-b))]
    exact mul_le_mul_of_nonneg_left (bounds _ (fun j => hu (j+m))).2 (pow_nonneg hb m)

/-- Depth used for the scalar group at dyadic scale 2 to the power -n.
The largest possible continuation has radius M/(1-b). -/
noncomputable def dyadicDepth (b M : ℝ) (hb : 0 ≤ b) (hb' : b < 1) (n : ℕ) : ℕ :=
  ConstantStride.firstDepth (2 * (M / (1-b))) b ((2:ℝ)⁻¹ ^ n)
    (ConstantStride.exists_depth hb hb' (by positivity))

/-- For a scalar projected code with one contraction and bounded measurable
digits, the finite prefix at the actual stopping depth has the same coarse
entropy rate as the infinite scalar code. The digit law can be dependent. -/
theorem scalar_prefix_entropy_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {b M α : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hM : 0 ≤ M)
    (u : ℕ → Ω → ℝ) (hmu : ∀ j, Measurable (u j))
    (hu : ∀ᵐ ω ∂μ, ∀ j, |u j ω| ≤ M)
    (hfull : Filter.Tendsto (fun n : ℕ => meshEntropy μ ((2:ℝ)⁻¹ ^ n) (M / (1-b))
      (fun ω => ∑' j : ℕ, b^j * u j ω) / n) Filter.atTop (𝓝 α)) :
    Filter.Tendsto (fun n : ℕ => meshEntropy μ ((2:ℝ)⁻¹ ^ n) (M / (1-b))
      (fun ω => ∑ j ∈ range (dyadicDepth b M hb hb' n), b^j * u j ω) / n)
      Filter.atTop (𝓝 α) := by
  let B := M / (1-b)
  let d := dyadicDepth b M hb hb'
  let P (n : ℕ) (ω : Ω) := ∑ j ∈ range (d n), b^j * u j ω
  let Y (ω : Ω) := ∑' j : ℕ, b^j * u j ω
  have hP (n : ℕ) : Measurable (P n) :=
    (range (d n)).measurable_fun_sum (fun j _ => measurable_const.mul (hmu j))
  have hY : Measurable Y := Measurable.tsum (fun j => measurable_const.mul (hmu j))
  have htail (ω : Ω) (hw : ∀ j, |u j ω| ≤ M) (n : ℕ) :=
    scalar_tail_bounds hb hb' hM (fun j => u j ω) hw (d n)
  have hclose (n : ℕ) : ∀ᵐ ω ∂μ, |P n ω - Y ω| ≤ (2:ℝ)⁻¹ ^ n := by
    have hscale : 0 < (2:ℝ)⁻¹ ^ n := by positivity
    have hh : (2*B) * b^(d n) ≤ (2:ℝ)⁻¹ ^ n :=
      (ConstantStride.firstDepth_spec
        (a := 2*B) (b := b) (ConstantStride.exists_depth hb hb' hscale)).1
    have hpos := mul_nonneg (div_nonneg hM (sub_pos.mpr hb').le) (pow_nonneg hb (d n))
    filter_upwards [hu] with ω hω
    rw [abs_sub_comm]
    exact (htail ω hω n).2.2.trans (by dsimp [B] at hh; linarith)
  apply meshEntropy_rate_of_close μ (fun _ => by positivity) hP hY _ _ hclose hfull
  · exact fun n => hu.mono fun ω hω => (htail ω hω n).2.1
  · exact hu.mono fun ω hω => (htail ω hω 0).1

end BanajiYu.DyadicEntropy

#print axioms BanajiYu.DyadicEntropy.entropy_le_of_adjacent
#print axioms BanajiYu.DyadicEntropy.meshEntropy_stability
#print axioms BanajiYu.DyadicEntropy.meshEntropy_rate_of_close
#print axioms BanajiYu.DyadicEntropy.scalar_tail_bounds
#print axioms BanajiYu.DyadicEntropy.scalar_prefix_entropy_rate
