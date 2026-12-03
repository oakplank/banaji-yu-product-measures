import NaturalPrefixLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Specialize the Bernoulli inverse estimate to the original deterministic
stop and its fineBits observable. All constants disappear after normalization. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory Topology
noncomputable section

theorem original_stop_comparable {diam T : ℝ} (hd : 1 ≤ diam) (hT : 0 < T) :
    ∃ L : ℕ, ∀ n : ℕ, Real.exp (-T)^(depth diam T n) ≤ mesh n ∧
      mesh n ≤ (L:ℝ)*Real.exp (-T)^(depth diam T n) := by
  let b := Real.exp (-T)
  let L := ⌈diam/b⌉₊+1
  have hb : 0 < b := Real.exp_pos _
  have hdiam : 0 < diam := zero_lt_one.trans_le hd
  have dL : diam/b ≤ L := by
    dsimp [L]
    push_cast
    linarith [Nat.le_ceil (diam/b)]
  refine ⟨L,?_⟩
  intro n
  let k := depth diam T n
  have stop : diam*b^k ≤ mesh n := (depth_le_iff hdiam hT n k).mp le_rfl
  constructor
  · exact (le_mul_of_one_le_left (pow_nonneg hb.le k) hd).trans stop
  · change mesh n ≤ L*b^k
    by_cases hk : k = 0
    · rw [hk,pow_zero,mul_one]
      calc
        _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        _ ≤ _ := by dsimp [L]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈diam/b⌉₊]
    · obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have prev : mesh n < diam*b^a := by
        by_contra! bad
        have : k ≤ a := (depth_le_iff hdiam hT n a).mpr bad
        omega
      rw [ha,pow_succ]
      calc
        mesh n ≤ diam*b^a := prev.le
        _ = (diam/b)*(b^a*b) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right dL (mul_nonneg (pow_nonneg hb.le _) hb.le)

theorem in_measure_of_mean_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : ℕ → Ω → ℝ) (c : ℝ) (ig : ∀ n, Integrable (g n) μ) (nn : ∀ n ω, 0 ≤ g n ω)
    (bound : ∀ᶠ n : ℕ in atTop, ∀ ω, |f n ω-c| ≤ g n ω)
    (lim : Tendsto (fun n : ℕ => ∫ ω, g n ω ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ => c) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε he
  have l : Tendsto (fun n : ℕ => (∫ ω, g n ω ∂μ)/ε) atTop (𝓝 0) := by simpa using lim.div_const ε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [bound] with n hn
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (nn n)) (ig n) ε
  have m : μ.real {ω | ε ≤ ‖f n ω-c‖} ≤ μ.real {ω | ε ≤ g n ω} :=
    measureReal_mono (fun ω hw => (show ε ≤ |f n ω-c| by
      change ε ≤ ‖f n ω-c‖ at hw
      simpa only [Real.norm_eq_abs] using hw).trans (hn ω))
  exact m.trans ((le_div_iff₀ he).mpr (by linarith))

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

/-- This is the inverse premise for the exact original fineBits expression.
It is derived for the Bernoulli scalar factor whenever its actual rate is
strictly less than one bit per level. -/
theorem original_prefix_inverse (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {T M rad : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-T)) ≤ rad) (hdiam : 1 ≤ 2*rad)
    (hd : ∀ u x, |d u x| ≤ M) (q : ℕ) (hq : 0 < q) (hsub : rate Q (Real.exp (-T)) d p rad < Real.log 2) :
    let μ := digitMeasure (fun _ : ℕ => Q)
    TendstoInMeasure μ (fun n ω =>
      fineBits (2*rad) T q (fun j => d (ω j)) (fun j => p (ω j)) n/n -
      fineBits (2*rad) T 0 (fun j => d (ω j)) (fun j => p (ω j)) n/n) atTop (fun _ => 0) := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  let b := Real.exp (-T)
  let K := depth (2*rad) T
  let X := fun n => prefixExtra b d p (K n) n (q*n)
  have hb : 0 < b := Real.exp_pos _
  have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
  have lg := Real.log_pos one_lt_two
  obtain ⟨L,cut⟩ := original_stop_comparable hdiam hT
  have lim := mean_prefix_surplus_vanish Q d p hb hlt hM hr hd K q L hq (fun n => (cut n).1) (fun n => (cut n).2) hsub
  let g := fun n ω => X n ω/((n:ℝ)*Real.log 2)
  have nn (n ω) : 0 ≤ X n ω := prefix_extra_nonneg d p hb hlt hM hr hd _ _ _ ω
  apply in_measure_of_mean_bound μ _ g 0 (fun n => (prefix_extra_integrable ..).div_const _)
    (fun n ω => div_nonneg (nn n ω) (mul_nonneg (Nat.cast_nonneg n) lg.le))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
    intro ω
    let π := (rulePrefix b d p (K n) ω).toMeasure
    have eq : fineBits (2*rad) T q (fun j => d (ω j)) (fun j => p (ω j)) n/n -
        fineBits (2*rad) T 0 (fun j => d (ω j)) (fun j => p (ω j)) n/n = g n ω := by
      change dyadicBits π ((q+1)*n)/n - dyadicBits π ((0+1)*n)/n =
        ((dyadicBits π (n+q*n)-dyadicBits π n)*Real.log 2)/((n:ℝ)*Real.log 2)
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (q*n) n]
      field_simp [lg.ne']
    rw [eq,sub_zero,abs_of_nonneg (div_nonneg (nn n ω) (mul_nonneg (Nat.cast_nonneg n) lg.le))]
  · have l := lim.mul_const ((q:ℝ)/Real.log 2)
    rw [zero_mul] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have q0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have n0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change ((∫ ω, X n ω ∂μ)/((q*n:ℕ):ℝ))*((q:ℝ)/Real.log 2) = ∫ ω, X n ω/((n:ℝ)*Real.log 2) ∂μ
    rw [integral_div,Nat.cast_mul]
    field_simp

end
end BanajiYu.Components

#print axioms BanajiYu.Components.original_stop_comparable
#print axioms BanajiYu.Components.in_measure_of_mean_bound
#print axioms BanajiYu.Components.original_prefix_inverse
