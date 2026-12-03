import OriginalStopEntropy
import RenewalLaw

/-! The entropy rate of the genuine Bernoulli scalar law, under the exact
exponential distinction of projected finite words. The rate, the coarse
observation and the inverse conclusion are all produced from that law. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

theorem iid_reward_mean (Q : PMF R) (f : R → ℝ) :
    ∀ᵐ ω ∂(digitMeasure (fun _ : ℕ => Q)), Tendsto (fun k : ℕ => (∑ i ∈ range k,f (ω i))/k)
      atTop (𝓝 (∑ r, (Q r).toReal*f r)) := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  let E := fun (i : ℕ) (ω : ℕ → R) => ω i
  have ev (i) : μ.map (E i) = Q.toMeasure := Measure.infinitePi_map_eval _ i
  have iid : iIndepFun E μ := iIndepFun_infinitePi (P := fun _ : ℕ => Q.toMeasure)
    (X := fun _ => id) (fun _ => measurable_id)
  have ident (i) : IdentDistrib (E (i+1)) (E 1) μ μ :=
    ⟨(measurable_pi_apply _).aemeasurable,(measurable_pi_apply _).aemeasurable,(ev _).trans (ev _).symm⟩
  have law := (freshTail_of_rules E f (fun _ _ he => iid.indepFun (by omega)) ident).ae_mean
  have mean : (∫ ω, f (E 1 ω) ∂μ) = ∑ r, (Q r).toReal*f r := calc
    _ = ∫ r, f r ∂Q.toMeasure := by rw [← ev 1,integral_map (measurable_pi_apply _).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable]
    _ = _ := Q.integral_eq_sum f
  rw [mean] at law
  exact law

theorem original_coarse_probability (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {T M rad : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-T)) ≤ rad) (hdiam : 1 ≤ 2*rad)
    (hd : ∀ u x, |d u x| ≤ M) :
    let b := Real.exp (-T)
    let μ := digitMeasure (fun _ : ℕ => Q)
    TendstoInMeasure μ (fun n ω =>
      fineBits (2*rad) T 0 (fun j => d (ω j)) (fun j => p (ω j)) n/n) atTop (fun _ => rate Q b d p rad/Real.log 2) := by
  let b := Real.exp (-T)
  let μ := digitMeasure (fun _ : ℕ => Q)
  let α := rate Q b d p rad
  let H := fun n ω => meshH (ruleLaw b d p ω) rad n
  let C := Real.log 3/Real.log 2
  let g := fun (n : ℕ) ω => C/n+|H n ω-α*n|/((n:ℝ)*Real.log 2)
  have lg := Real.log_pos one_lt_two
  have hb : 0 < b := Real.exp_pos _
  have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
  have c0 : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num)) lg.le
  have ig (n : ℕ) : Integrable (g n) μ := (integrable_const _).add
    (((mesh_integrable μ b d p rad n).sub (integrable_const (α*n))).abs.div_const _)
  have nn (n : ℕ) (ω) : 0 ≤ g n ω := add_nonneg (div_nonneg c0 (Nat.cast_nonneg n))
    (div_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg n) lg.le))
  apply in_measure_of_mean_bound μ _ g _ ig nn
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have mr : 0 < (n:ℝ) := by exact_mod_cast hn
    intro ω
    let ν := ruleLaw b d p ω
    let y := fineBits (2*rad) T 0 (fun j => d (ω j)) (fun j => p (ω j)) n
    let x := dyadicBits ν n
    have inst : IsProbabilityMeasure ν := rule_prob ..
    have hν := rule_bounded hb hlt hM hr d p hd ω
    have err : |y-x| ≤ C := coarse_prefix_error hT (by linarith) hM _ _ (fun j => hd (ω j)) hr n
    have eq : y/n-α/Real.log 2 = (y-x)/n+(H n ω-α*n)/((n:ℝ)*Real.log 2) := by
      change y/n-α/Real.log 2 = (y-x)/n+(meshH ν rad n-α*n)/((n:ℝ)*Real.log 2)
      rw [meshH_in_bits ν rad hν n]
      dsimp [x]
      field_simp; ring
    change |y/n-α/Real.log 2| ≤ _
    rw [eq]
    apply (abs_add_le ..).trans
    simp only [abs_div,abs_of_pos mr,abs_of_pos (mul_pos mr lg)]
    exact add_le_add (div_le_div_of_nonneg_right err mr.le) le_rfl
  · have absrate := mean_abs_rate Q d p hb hlt hM hr hd
    have lim := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C).add (absrate.div_const (Real.log 2))
    rw [zero_div,add_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have irr : Integrable (fun ω => |H n ω-α*n|/((n:ℝ)*Real.log 2)) μ :=
      ((mesh_integrable μ b d p rad n).sub (integrable_const (α*n))).abs.div_const _
    change C/n+((∫ ω, |H n ω-α*n| ∂μ)/n)/Real.log 2 = ∫ ω, C/n+|H n ω-α*n|/((n:ℝ)*Real.log 2) ∂μ
    rw [integral_add (integrable_const (C/n)) irr,integral_div]
    simp only [integral_const,probReal_univ,one_smul,div_div]
    rw [integral_div]

/-- In bits per dyadic level, the rate is the minimum of one and the original
mean digit entropy per unit log contraction. Only the exponential gap is
geometric input to this statement. The input rate can be zero. -/
theorem bernoulli_rate_formula (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {T M rad D : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-T)) ≤ rad) (hdiam : 1 ≤ 2*rad)
    (hd : ∀ u x, |d u x| ≤ M)
    (gap : ∀ᵐ ω ∂(digitMeasure (fun _ : ℕ => Q)), ExponentialGap T D (fun j => d (ω j))) :
    rate Q (Real.exp (-T)) d p rad / Real.log 2 = min 1 ((∑ u, (Q u).toReal*nats (p u))/T) := by
  let b := Real.exp (-T)
  let μ := digitMeasure (fun _ : ℕ => Q)
  let α := rate Q b d p rad / Real.log 2
  let s := (∑ u, (Q u).toReal*nats (p u))/T
  let q := ⌈D/T⌉₊+1
  have hq : 0 < q := Nat.zero_lt_succ _
  have fineScale : D/T < ((q+1:ℕ):ℝ) := by dsimp [q]; push_cast; linarith [Nat.le_ceil (D/T)]
  let F := fun l (n : ℕ) (ω : ℕ → R) => fineBits (2*rad) T l (fun j => d (ω j)) (fun j => p (ω j)) n/n
  have lg := Real.log_pos one_lt_two
  have cap : α ≤ 1 := (div_le_one lg).mpr (rate_bounds Q b d p rad).2.1
  have mean := iid_reward_mean Q (fun u => nats (p u))
  have fine : ∀ᵐ ω ∂μ, Tendsto (fun n => F q n ω) atTop (𝓝 s) := by
    filter_upwards [gap,mean] with ω hg hm
    exact fine_entropy_limit hdiam hT q fineScale _ _ hg hm
  have coarse := original_coarse_probability Q d p hT hM hr hdiam hd
  obtain ⟨z,hz,zc⟩ := coarse.exists_seq_tendsto_ae
  have dom (n : ℕ) (ω : ℕ → R) : F 0 n ω ≤ F q n ω := by
    have hb : 0 < b := Real.exp_pos _
    have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
    let k := depth (2*rad) T n
    let π := (rulePrefix b d p k ω).toMeasure
    have h := prefix_extra_nonneg d p hb hlt hM hr hd k n (q*n) ω
    change 0 ≤ (dyadicBits π (n+q*n)-dyadicBits π n)*Real.log 2 at h
    have lt' := sub_nonneg.mp (nonneg_of_mul_nonneg_left h lg)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    change dyadicBits π ((0+1)*n) ≤ dyadicBits π ((q+1)*n)
    simpa only [Nat.add_mul,Nat.one_mul,Nat.zero_mul,Nat.zero_add,Nat.add_comm (q*n) n] using lt'
  have upper : α ≤ s := by
    obtain ⟨ω,hc,hf⟩ := (zc.and fine).exists
    exact le_of_tendsto_of_tendsto hc (hf.comp hz.tendsto_atTop) (Eventually.of_forall fun n => dom (z n) ω)
  change α = min 1 s
  by_cases sub : α < 1
  · have below : rate Q b d p rad < Real.log 2 := by simpa using (div_lt_iff₀ lg).mp sub
    have inv := original_prefix_inverse Q d p hT hM hr hdiam hd q hq below
    obtain ⟨z',hz',hi⟩ := (inv.comp hz.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ω,hc,hf,hinv⟩ := (zc.and (fine.and hi)).exists
    have both := ((hf.comp hz.tendsto_atTop).comp hz'.tendsto_atTop).sub (hc.comp hz'.tendsto_atTop)
    have same : s-α=0 := tendsto_nhds_unique both hinv
    rw [min_eq_right (by linarith)]
    linarith
  · rw [show α=1 from le_antisymm cap (le_of_not_gt sub)] at upper ⊢
    exact (min_eq_left upper).symm

end
end BanajiYu.Components

#print axioms BanajiYu.Components.iid_reward_mean
#print axioms BanajiYu.Components.original_coarse_probability
#print axioms BanajiYu.Components.bernoulli_rate_formula
