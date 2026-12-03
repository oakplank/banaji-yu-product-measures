import MeanGain
import EntropyBudget

/-! The limiting entropy budget forces the total high-row mass to vanish.
The stop depth is deterministic and both comparisons use its actual scale. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

theorem mean_high_vanish (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad ε : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (K : ℕ → ℕ) (q L : ℕ) (hq : 0 < q)
    (hs : ∀ n, b^(K n) ≤ mesh n) (hL : ∀ n, mesh n ≤ (L:ℝ)*b^(K n))
    (he : 0 < ε) (he1 : ε < 1) (hdim : 2*rad ≤ ε⁻¹) (ha : (L:ℝ) ≤ ε⁻¹)
    (hsub : rate Q b d p rad < (1-ε)*Real.log 2) :
    let μ := digitMeasure (fun _ : ℕ => Q)
    Tendsto (fun n : ℕ => ∫ ω, prefixHigh b d p (b^(K n)) rad ε (K n) n (q*n) ω ∂μ) atTop (𝓝 0) := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  let H := observed Q b d p rad
  let C := stopLoss L rad
  let v := fun n : ℕ => ∫ ω, prefixHigh b d p (b^(K n)) rad ε (K n) n (q*n) ω ∂μ
  have budget := mean_increment_budget H (rate Q b d p rad) C q hq (observed_rate_limit Q d p hb hlt hM hr hd)
  change Tendsto v atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro t ht
  let ρ := t/2
  have hρ : 0 < ρ := half_pos ht
  have rt : ρ < t := half_lt_self ht
  obtain ⟨γ,hγ,win⟩ := stopped_tail_gain_sets Q d p hb hlt hM hr hd he he1 hdim hsub ρ hρ
  let δ := (t-ρ)*γ*Real.log 2
  have hδ : 0 < δ := mul_pos (mul_pos (sub_pos.mpr rt) hγ) (Real.log_pos one_lt_two)
  filter_upwards [(mul_width_atTop hq).eventually win,budget.eventually_lt_const hδ,eventually_gt_atTop (0:ℕ)] with n hw hn hp
  let m := q*n
  have hm : 0 < m := Nat.mul_pos hq hp
  have mr : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨E,mE,hE⟩ := hw
  let D := (ruleShift (K n)) ⁻¹' E
  have mD : MeasurableSet D := (rule_shift_preserving Q (K n)).measurable mE
  have pe : μ.real D < ρ := (hE (K n)).1
  have det := mean_stopped_surplus Q d p hb hlt hM hr hd (K n) n m L hm hγ.le
    (hs n) (hL n) ha D mD (hE (K n)).2
  change H m+(v n-μ.real D)*(γ*m*Real.log 2) ≤ H (n+m)-H n+C at det
  have out : (H (n+m)-H n-H m+C) < δ*m := (div_lt_iff₀ mr).mp hn
  have nn : 0 ≤ v n := integral_nonneg fun ω => (prefix_high_bounds d p hb hlt hM hr hd
    (b^(K n)) ε (K n) n m ω).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  by_contra! hyp
  have positive : 0 < γ*m*Real.log 2 := mul_pos (mul_pos hγ mr) (Real.log_pos one_lt_two)
  have low := mul_lt_mul_of_pos_right (show t-ρ < v n-μ.real D by linarith) positive
  dsimp [δ] at out
  linarith only [det,out,show (t-ρ)*γ*Real.log 2*m < (v n-μ.real D)*(γ*m*Real.log 2) by
    convert low using 1
    ring]

end
end BanajiYu.Components

#print axioms BanajiYu.Components.mean_high_vanish
