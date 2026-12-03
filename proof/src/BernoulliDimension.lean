import BernoulliScalarRate
import PathFrostman

/-! The observed rate supplies a single fixed block with enough merged-bin
information. Its conditional letter laws exhaust each actual scalar law by
restrictions with a common exponent. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal NNReal BigOperators Topology MeasureTheory
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

theorem scalar_null_below_rate (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {T M rad : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-T)) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (s : ℝ≥0) (hs : 0 < s)
    (below : (s:ℝ)*Real.log 2 < rate Q (Real.exp (-T)) d p rad) :
    ∀ᵐ ω ∂(digitMeasure (fun _ : ℕ => Q)), ∀ E : Set ℝ,
      MeasurableSet E → dimH E < (s:ℝ≥0∞) → ruleLaw (Real.exp (-T)) d p ω E = 0 := by
  let b := Real.exp (-T)
  have hb : 0 < b := Real.exp_pos _
  have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
  have rad0 : 0 ≤ rad := (div_nonneg hM (sub_pos.mpr hlt).le).trans hr
  let K := ⌈rad+1⌉₊
  let C := 2*(K:ℝ)+1
  have cp : 0 < C := by dsimp [C]; positivity
  let stop := depth (rad+1) T
  have tlim := ((depth_ratio (show 1 ≤ rad+1 by linarith) hT).const_mul ((s:ℝ)*T)).add
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (Real.log C+Real.log 3))
  have htlim : ((s:ℝ)*T)*(Real.log 2/T)+0 < rate Q b d p rad := by
    rw [add_zero,show ((s:ℝ)*T)*(Real.log 2/T) = s*Real.log 2 by field_simp]
    exact below
  have ev := tlim.eventually_lt (observed_rate_limit Q d p hb hlt hM hr hd) htlim
  have positive := (depth_atTop (diam := rad+1) hT).eventually_gt_atTop (0:ℕ)
  obtain ⟨j,hraw,hN,hj⟩ := (ev.and (positive.and (eventually_gt_atTop (0:ℕ)))).exists
  let N := stop j
  have inst : NeZero N := ⟨hN.ne'⟩
  have jr : 0 < (j:ℝ) := by exact_mod_cast hj
  have hscale : (rad+1)*b^N ≤ mesh j := (depth_le_iff (by linarith : 0 < rad+1) hT j N).mp le_rfl
  let β := b^N
  let g := groupD N b d
  let q := groupP N p
  let Q' := groupQ N Q
  let J := ∑ v, (Q' v).toReal*binEntropy β (g v) (q v)
  let τ := ((s:ℝ)*T)*N+Real.log C
  have hobs := block_entropy_from_observation N Q hb hlt hM hr d p hd j hscale
  change observed Q b d p rad j ≤ J+Real.log 3 at hobs
  change (s:ℝ)*T*((N:ℝ)/j)+(Real.log C+Real.log 3)/j < observed Q b d p rad j/j at hraw
  rw [← mul_div_assoc,← add_div,div_lt_div_iff_of_pos_right jr] at hraw
  have hτ : τ < J := by dsimp [τ]; linarith
  have hβ : 0 < β := pow_pos hb N
  have hb' : β < 1 := pow_lt_one₀ hb.le hlt hN.ne'
  have pos := sub_pos.mpr hb'
  have cost : Real.exp (-τ)*C ≤ β^(s:ℝ) := le_of_eq (by
    rw [Real.rpow_def_of_pos hβ,show Real.log β = N*(-T) by dsimp [β,b]; rw [Real.log_pow,Real.log_exp]]
    calc
      _ = Real.exp (-τ)*Real.exp (Real.log C) := by rw [Real.exp_log cp]
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [τ]; ring)
  let B := 1+∑ v, ∑ z, |info β (g v) (q v) z|
  have Bpos : 0 < B := by dsimp [B]; positivity
  have bound (v) (z) : |info β (g v) (q v) z| ≤ B := by
    have h := (single_le_sum (fun a _ => abs_nonneg (info β (g v) (q v) a)) (mem_univ z)).trans
      (single_le_sum (fun w _ => sum_nonneg (s := univ) (fun x _ => abs_nonneg (info β (g w) (q w) x))) (mem_univ v))
    dsimp [B]
    linarith
  let μ := digitMeasure (fun _ : ℕ => Q)
  have mp : MeasurePreserving (grouped N (R := R)) μ (digitMeasure (fun _ : ℕ => Q')) :=
    ⟨Measurable.of_eval (fun j => Measurable.of_eval (fun i => measurable_pi_apply (j*N+i))),grouped_rule_law N Q⟩
  have mean := mp.quasiMeasurePreserving.ae (iid_reward_mean Q' (fun v => binEntropy β (g v) (q v)))
  filter_upwards [mean] with ω hm
  let V := grouped N ω
  let d' := fun j => g (V j)
  let p' := fun j => q (V j)
  have dyn := eventual_bin_product β d' p' Bpos (fun j => bound (V j)) hm hτ
  have rhs : rad*(1-β)/(1-β) = rad := mul_div_cancel_right₀ _ pos.ne'
  have hsize (j) (z) : |d' j z| ≤ rad*(1-β) := finite_block_bound N hb _
    (fun i => (hd (V j i) (z i)).trans ((div_le_iff₀ (sub_pos.mpr hlt)).mp hr))
  have full := scalar_null_of_path_information hβ hb' (mul_nonneg rad0 pos.le) K
    (by rw [rhs]; exact Nat.le_ceil _) d' p' hsize s hs cost dyn
  rw [grouped_rule_scalar N hb hlt d p hd ω]
  exact full

/-- For almost every sequence of the original rules, every Borel set below
the actual entropy rate in bits per dyadic level has scalar mass zero. -/
theorem ae_scalar_null_below_rate (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {T M rad : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-T)) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) :
    let b := Real.exp (-T)
    let α := rate Q b d p rad/Real.log 2
    ∀ᵐ ω ∂(digitMeasure (fun _ : ℕ => Q)), ∀ E : Set ℝ,
      MeasurableSet E → dimH E < ENNReal.ofReal α → ruleLaw b d p ω E = 0 := by
  let b := Real.exp (-T)
  let α := rate Q b d p rad/Real.log 2
  let μ := digitMeasure (fun _ : ℕ => Q)
  have lg := Real.log_pos one_lt_two
  have hα : 0 ≤ α := div_nonneg (rate_bounds Q b d p rad).1 lg.le
  have good (q : ℚ) : ∀ᵐ ω ∂μ, 0 < (q:ℝ) → (q:ℝ) < α → ∀ E : Set ℝ,
      MeasurableSet E → dimH E < ENNReal.ofReal (q:ℝ) → ruleLaw b d p ω E = 0 := by
    by_cases valid : 0 < (q:ℝ) ∧ (q:ℝ) < α
    · have threshold : (((q:ℝ).toNNReal:ℝ≥0):ℝ)*Real.log 2 < rate Q b d p rad := by
        rw [Real.coe_toNNReal _ valid.1.le]
        exact (lt_div_iff₀ lg).mp valid.2
      have h := scalar_null_below_rate Q d p hT hM hr hd (q:ℝ).toNNReal
        (Real.toNNReal_pos.mpr valid.1) threshold
      exact h.mono fun _ hw _ _ => hw
    · exact Eventually.of_forall fun _ hq hq' => (valid ⟨hq,hq'⟩).elim
  filter_upwards [ae_all_iff.mpr good] with ω hw
  intro E hE hdim
  have he := (ENNReal.toReal_lt_toReal (Real.dimH_ne_top E) ENNReal.ofReal_ne_top).mpr hdim
  rw [ENNReal.toReal_ofReal hα] at he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  have hpos := ENNReal.toReal_nonneg.trans_lt hq
  apply hw q hpos hq' E hE
  apply (ENNReal.toReal_lt_toReal (Real.dimH_ne_top E) ENNReal.ofReal_ne_top).mp
  rwa [ENNReal.toReal_ofReal hpos.le]

theorem bernoulli_lower_hausdorff (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {T M rad D : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-T)) ≤ rad) (hdiam : 1 ≤ 2*rad)
    (hd : ∀ u x, |d u x| ≤ M)
    (gap : ∀ᵐ ω ∂(digitMeasure (fun _ : ℕ => Q)), ExponentialGap T D (fun j => d (ω j))) :
    ∀ᵐ ω ∂(digitMeasure (fun _ : ℕ => Q)), ∀ E : Set ℝ, MeasurableSet E →
      dimH E < ENNReal.ofReal (min 1 ((∑ u, (Q u).toReal*nats (p u))/T)) →
      ruleLaw (Real.exp (-T)) d p ω E = 0 := by
  rw [← bernoulli_rate_formula Q d p hT hM hr hdiam hd gap]
  exact ae_scalar_null_below_rate Q d p hT hM hr hd

end
end BanajiYu.Components

#print axioms BanajiYu.Components.scalar_null_below_rate
#print axioms BanajiYu.Components.ae_scalar_null_below_rate
#print axioms BanajiYu.Components.bernoulli_lower_hausdorff

