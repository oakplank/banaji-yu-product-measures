import DyadicEntropyStability
import ScalarDimension
import Mathlib.Probability.ProductMeasure

/-! The coarse and fine entropies in the scalar argument use the same word law.
Here we sample the entire independent digit sequence, identify its finite
marginals with the prefix law, and compare the two real-valued outputs. -/

open Filter Finset MeasureTheory
open scoped Topology BigOperators ENNReal

namespace BanajiYu.Prefix

noncomputable section

/-- Corollary 4.13 supplies a strict lower bound on the pointwise lower limit
of the component scores on a large set of paths. At coarse level n the same
mass bound holds for the score over q*n levels after the original stop.
The test may vary with the number of levels. -/
theorem component_test_at_stopped_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → Ω} (stationary : MeasurePreserving S μ μ) (diam T : ℝ)
    (q : ℕ) (hq : 0 < q) (score : ℕ → Ω → ℝ)
    (measurable : ∀ k, Measurable (score k)) (nonnegative : ∀ k w, 0 ≤ score k w)
    {threshold : ℝ} {mass : ℝ≥0∞}
    (good : mass < μ {w | threshold < liminf (fun k : ℕ => score k w) atTop}) :
    ∀ᶠ n : ℕ in atTop, mass < μ {w | threshold < score (q*n) (S^[depth diam T n] w)} := by
  let stable := fun k : ℕ => {w | ∀ M ≥ k, threshold < score M w}
  have mono : Monotone stable := fun _ _ h _ hw M hM => hw M (h.trans hM)
  have covered : {w | threshold < liminf (fun k : ℕ => score k w) atTop} ⊆
      ⋃ k, stable k := by
    intro w hw
    have holds := eventually_lt_of_lt_liminf hw
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun k => nonnegative k w)))
    obtain ⟨k, hk⟩ := eventually_atTop.mp holds
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have enough := good.trans_le (measure_mono covered)
  obtain ⟨k, hk⟩ := ((tendsto_measure_iUnion_atTop (μ := μ) mono).eventually
    (Ioi_mem_nhds enough)).exists
  filter_upwards [eventually_ge_atTop k] with n hn
  let event := {w | threshold < score (q*n) w}
  have hqn : n ≤ q*n := by simpa using Nat.mul_le_mul_right n hq
  have hin : stable k ⊆ event := fun _ hw => hw (q*n) (hn.trans hqn)
  have hev : MeasurableSet event := measurableSet_lt measurable_const (measurable _)
  change mass < μ ((S^[depth diam T n]) ⁻¹' event)
  rw [(stationary.iterate _).measure_preimage hev.nullMeasurableSet]
  exact lt_of_lt_of_le hk (measure_mono hin)

/-- Compute the entropy in bits of the actual output measure by summing the
cell masses on the sample space. A bounded sample has only finitely many cells. -/
theorem dyadicBits_of_sample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {B : ℝ}
    (bounded : ∀ᵐ w ∂μ, |X w| ≤ B) (n : ℕ) :
    dyadicBits (μ.map X) n =
      DyadicEntropy.meshEntropy μ (((2 : ℝ)^n)⁻¹) B X / Real.log 2 := by
  classical
  let h := ((2 : ℝ)^n)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  let f := fun w => cell n (X w)
  let I := Icc ⌊-B/h⌋ ⌊B/h⌋
  have cf (w) : f w = ⌊X w / h⌋ := by simp [f, cell, h, div_eq_mul_inv, mul_comm]
  have hc : Measurable (cell n) := by unfold cell; fun_prop
  have mass (k : ℤ) : ((μ.map X).map (cell n)) {k} = μ (f ⁻¹' {k}) := by
    rw [Measure.map_apply hc (measurableSet_singleton k),
      Measure.map_apply hX (hc (measurableSet_singleton k))]
    rfl
  have term (k : ℤ) : summand (((μ.map X).map (cell n)) {k}) =
      Real.negMulLog (μ.real (f ⁻¹' {k})) := by
    simp [mass, summand, Measure.real, Real.negMulLog]
  have inCells (w) (hw : |X w| ≤ B) : f w ∈ I := by
    rw [cf]
    exact mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hw).1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hw).2 hh.le)⟩
  have zero (k : ℤ) (hk : k ∉ I) : Real.negMulLog (μ.real (f ⁻¹' {k})) = 0 := by
    have hm : μ.real (f ⁻¹' {k}) = μ.real ∅ := by
      apply measureReal_congr
      filter_upwards [bounded] with w hw
      apply propext
      change (f w = k) ↔ False
      exact iff_false_intro (fun he => hk (he ▸ inCells w hw))
    simp [hm]
  rw [dyadicBits]
  simp_rw [term]
  rw [tsum_eq_sum zero]
  have hf : f = fun w => ⌊X w / h⌋ := funext cf
  rw [hf]
  rfl

variable {A : ℕ → Type*} [∀ j, Fintype (A j)] [∀ j, MeasurableSpace (A j)]
  [∀ j, MeasurableSingletonClass (A j)]

/-- The independent digit sequence at one fixed path of rules. -/
def digitMeasure (p : (j : ℕ) → PMF (A j)) : Measure ((j : ℕ) → A j) :=
  Measure.infinitePi (fun j => (p j).toMeasure)

instance (p : (j : ℕ) → PMF (A j)) : IsProbabilityMeasure (digitMeasure p) := by
  unfold digitMeasure
  infer_instance

/-- The first m coordinates of the infinite product have the finite word law,
including zero probabilities and positions with different alphabets. -/
theorem first_word_measure (p : (j : ℕ) → PMF (A j)) (m : ℕ) :
    (digitMeasure p).map (fun w (i : Fin m) => w i) =
      (wordLaw (fun i : Fin m => p i)).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro w
  let restrictWord := fun (v : (i : ℕ) → A i) (i : Fin m) => v i
  let cells : (i : ℕ) → Set (A i) := fun i => if hi : i < m then {w ⟨i, hi⟩} else Set.univ
  have box : restrictWord ⁻¹' {w} = Set.pi (range m) cells := by
    ext v
    change restrictWord v = w ↔ ∀ i ∈ range m, v i ∈ cells i
    constructor
    · intro he i hi
      have lt := mem_range.mp hi
      simpa [cells, lt, restrictWord] using congrFun he ⟨i, lt⟩
    · intro he
      funext i
      simpa [cells, i.isLt, restrictWord] using he i (mem_range.mpr i.isLt)
  have mr : Measurable restrictWord := Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [Measure.map_apply mr (measurableSet_singleton w), box,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), wordLaw_apply]
  have measurableCells (i : ℕ) (hi : i ∈ range m) : MeasurableSet (cells i) := by
    simp [cells, mem_range.mp hi]
  rw [digitMeasure, Measure.infinitePi_pi _ measurableCells,
    ← Fin.prod_univ_eq_prod_range (fun i => (p i).toMeasure (cells i)) m]
  apply prod_congr rfl
  intro i _
  simp [cells, i.isLt]

/-- The measured physical prefix agrees with the discrete pushforward of word weights. -/
theorem prefix_measure (b : ℝ) (digit : (j : ℕ) → A j → ℝ)
    (p : (j : ℕ) → PMF (A j)) (m : ℕ) :
    (digitMeasure p).map (fun w => ∑ j ∈ range m, b^j * digit j (w j)) =
      (prefixLaw b digit p m).toMeasure := by
  let f := fun (v : (j : ℕ) → A j) (i : Fin m) => v i
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hg : Measurable (prefixValue b digit m) := measurable_of_countable _
  have ids : (fun v => ∑ j ∈ range m, b^j * digit j (v j)) = prefixValue b digit m ∘ f := by
    funext v
    exact (Fin.sum_univ_eq_sum_range (fun j => b^j * digit j (v j)) m).symm
  rw [ids, ← Measure.map_map hg hf, first_word_measure, prefixLaw, PMF.toMeasure_map _ _ hg]

/-- The scalar law of the infinite continuation on the same digit space. -/
def fullScalarLaw (b : ℝ) (digit : (j : ℕ) → A j → ℝ) (p : (j : ℕ) → PMF (A j)) :
    Measure ℝ :=
  (digitMeasure p).map (fun w => ∑' j : ℕ, b^j * digit j (w j))

/-- At the actual stop, cutting the expansion changes its coarse cell entropy
by at most log₂(3) bits at every scale. No separation or limiting law is required. -/
theorem coarse_prefix_error {T R M : ℝ} (hT : 0 < T) (hR : 0 < R) (hM : 0 ≤ M)
    (digit : (j : ℕ) → A j → ℝ) (p : (j : ℕ) → PMF (A j))
    (bound : ∀ j a, |digit j a| ≤ M) (radius : M / (1 - Real.exp (-T)) ≤ R) (n : ℕ) :
    |fineBits (2*R) T 0 digit p n - dyadicBits (fullScalarLaw (Real.exp (-T)) digit p) n| ≤
      Real.log 3 / Real.log 2 := by
  let b := Real.exp (-T)
  let m := depth (2*R) T n
  let P := fun (w : (j : ℕ) → A j) => ∑ j ∈ range m, b^j * digit j (w j)
  let Y := fun (w : (j : ℕ) → A j) => ∑' j : ℕ, b^j * digit j (w j)
  have hb : 0 < b := Real.exp_pos _
  have hb' : b < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  have hdigit (j : ℕ) : Measurable fun (w : (j : ℕ) → A j) => b^j * digit j (w j) :=
    measurable_const.mul ((measurable_of_countable (digit j)).comp (measurable_pi_apply j))
  have hmP : Measurable P := (range m).measurable_fun_sum fun j _ => hdigit j
  have hmY : Measurable Y := Measurable.tsum hdigit
  have tail (w : (j : ℕ) → A j) :=
    DyadicEntropy.scalar_tail_bounds hb.le hb' hM (fun j => digit j (w j)) (fun j => bound j _) m
  have hP : ∀ᵐ w ∂(digitMeasure p), |P w| ≤ R :=
    Filter.Eventually.of_forall (fun w => (tail w).2.1.trans radius)
  have hY : ∀ᵐ w ∂(digitMeasure p), |Y w| ≤ R :=
    Filter.Eventually.of_forall (fun w => (tail w).1.trans radius)
  have reached : (2*R) * b^m ≤ ((2:ℝ)^n)⁻¹ := (depth_le_iff (by positivity) hT n m).mp le_rfl
  have near : ∀ᵐ w ∂(digitMeasure p), |P w - Y w| ≤ ((2:ℝ)^n)⁻¹ := by
    apply Filter.Eventually.of_forall
    intro w
    rw [abs_sub_comm]
    exact (tail w).2.2.trans ((mul_le_mul_of_nonneg_right (radius.trans (by linarith))
      (pow_nonneg hb.le m)).trans reached)
  have h := DyadicEntropy.meshEntropy_stability (digitMeasure p) (by positivity) hmP hmY hP hY near
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprefix : (digitMeasure p).map P = (prefixLaw b digit p m).toMeasure :=
    prefix_measure ..
  simp only [fineBits, zero_add, one_mul]
  change |dyadicBits (prefixLaw b digit p m).toMeasure n - dyadicBits ((digitMeasure p).map Y) n| ≤ _
  rw [← hprefix, dyadicBits_of_sample _ hmP hP, dyadicBits_of_sample _ hmY hY, ← sub_div,
    abs_div, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right h hlog.le

/-- The coarse prefix premise in the scalar dimension formula follows from the
coarse entropy rate of the infinite law, in the same bits per dyadic level. -/
theorem coarse_prefix_limit {T R M α : ℝ} (hT : 0 < T) (hR : 0 < R) (hM : 0 ≤ M)
    (digit : (j : ℕ) → A j → ℝ) (p : (j : ℕ) → PMF (A j))
    (bound : ∀ j a, |digit j a| ≤ M) (radius : M / (1 - Real.exp (-T)) ≤ R)
    (hfull : Tendsto (fun n : ℕ => dyadicBits (fullScalarLaw (Real.exp (-T)) digit p) n / n)
      atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => fineBits (2*R) T 0 digit p n / n) atTop (𝓝 α) := by
  let F := fun n => fineBits (2*R) T 0 digit p n
  let Y := dyadicBits (fullScalarLaw (Real.exp (-T)) digit p)
  have hd : Tendsto (fun n : ℕ => (F n - Y n) / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => (Real.log 3 / Real.log 2) / n) _
      (tendsto_const_div_atTop_nhds_zero_nat _)
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right (coarse_prefix_error hT hR hM digit p bound radius n)
      (Nat.cast_nonneg n)
  simpa [F, Y, sub_div] using hd.add hfull

/-- Scalar dimension from the full law's coarse entropy rate and the inverse
entropy estimate on its prefixes. The finite word laws, the passage from the
infinite law to its prefix, and the fine entropy limit are derived here. -/
theorem scalar_dimension_of_full_and_inverse {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {letters : Ω → ℕ → Type*}
    [∀ w j, Fintype (letters w j)] [∀ w j, MeasurableSpace (letters w j)]
    [∀ w j, MeasurableSingletonClass (letters w j)]
    {R T M D J α : ℝ} (hd : 1 ≤ 2*R) (hT : 0 < T) (hM : 0 ≤ M) (hα : α ≤ 1)
    (q : ℕ) (hq : D / T < ((q+1 : ℕ) : ℝ))
    (digit : (w : Ω) → (j : ℕ) → letters w j → ℝ) (p : (w : Ω) → (j : ℕ) → PMF (letters w j))
    (bound : ∀ w j a, |digit w j a| ≤ M) (radius : M / (1 - Real.exp (-T)) ≤ R)
    (gap : ∀ᵐ w ∂μ, ExponentialGap T D (digit w))
    (mean : ∀ᵐ w ∂μ, Tendsto (fun m : ℕ => (∑ j ∈ range m, nats (p w j)) / m) atTop (𝓝 J))
    (full : ∀ᵐ w ∂μ, Tendsto (fun n : ℕ =>
      dyadicBits (fullScalarLaw (Real.exp (-T)) (digit w) (p w)) n / n) atTop (𝓝 α))
    (inverse : α < 1 → TendstoInMeasure μ (fun n w =>
      fineBits (2*R) T q (digit w) (p w) n / n - fineBits (2*R) T 0 (digit w) (p w) n / n)
      atTop (fun _ => 0)) :
    α = min 1 (J / T) := by
  apply scalar_dimension_of_coarse_and_inverse hd hT hα q hq digit p gap mean _ inverse
  filter_upwards [full] with w hw
  exact coarse_prefix_limit hT (by linarith) hM (digit w) (p w) (bound w) radius hw

end

end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.component_test_at_stopped_tail
#print axioms BanajiYu.Prefix.dyadicBits_of_sample
#print axioms BanajiYu.Prefix.first_word_measure
#print axioms BanajiYu.Prefix.prefix_measure
#print axioms BanajiYu.Prefix.coarse_prefix_error
#print axioms BanajiYu.Prefix.coarse_prefix_limit
#print axioms BanajiYu.Prefix.scalar_dimension_of_full_and_inverse
