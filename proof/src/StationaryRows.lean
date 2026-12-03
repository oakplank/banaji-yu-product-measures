import StationaryBudget
import StationaryGain

/-! Positive-entropy rows of the stopped physical prefix have vanishing
probability mass. Only the observed increment and the shifted bad-tail set
enter the probability estimate. No independence between them is needed. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]
  (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

omit [MeasurableSpace Ω] in
theorem orbit_shift (k : ℕ) (w : Ω) : ruleShift k (orbit T w) = orbit T (T^[k] w) := by
  funext j
  exact Function.iterate_add_apply T j k w

theorem rows_vanish (stat : MeasurePreserving T P P) {b M rad ε : ℝ} (hb : 0<b) (hlt : b<1)
    (hM : 0≤M) (hr : M/(1-b) ≤ rad) (hd : ∀ v z,|d v z| ≤ M)
    (mn : MeasurableLaw (law T d p b)) (low : LowerWindows P (law T d p b) rad)
    (K : ℕ → ℕ) (q L : ℕ) (hq : 0<q) (hs : ∀ n,b^(K n) ≤ mesh n) (hL : ∀ n,mesh n ≤ (L:ℝ)*b^(K n))
    (he : 0<ε) (he1 : ε<1) (hdim : 2*rad ≤ ε⁻¹) (ha : (L:ℝ) ≤ ε⁻¹)
    (sub : upperRate P (law T d p b) rad < (1-ε)*Real.log 2) :
    TendstoInMeasure P (fun n w => prefixHigh b d p (b^(K n)) rad ε (K n) n (q*n) (orbit T w)) atTop (fun _ => 0) := by
  let ν := law T d p b
  let C := stopLoss L rad
  let V := fun n w => prefixHigh b d p (b^(K n)) rad ε (K n) n (q*n) (orbit T w)
  have prob (w) : IsProbabilityMeasure (ν w) := rule_prob b d p (orbit T w)
  have env (w) : ∀ᵐ x ∂(ν w),|x| ≤ rad := rule_bounded hb hlt hM hr d p hd (orbit T w)
  have raw (n w) {γ : ℝ} (hm : 0<q*n) (good : γ=0 ∨ gainsAt (ν (T^[K n] w)) (q*n) ε γ) :
      meshH (ν (T^[K n] w)) rad (q*n) + V n w*(γ*((q*n:ℕ):ℝ)*Real.log 2) ≤
        meshH (ν w) rad (n+q*n)-meshH (ν w) rad n+C := by
    have g : γ=0 ∨ gainsAt (ruleLaw b d p (ruleShift (K n) (orbit T w))) (q*n) ε γ := by
      rw [orbit_shift]
      exact good
    have h := rule_stopped_surplus d p hb hlt hM hr hd (K n) n (q*n) L hm (hs n) (hL n) ha (orbit T w) g
    rw [orbit_shift] at h
    exact h
  have pos (n w) : 0 ≤ increment T ν rad C K q n w := by
    by_cases zm : q*n=0
    · simp [increment,zm]
    · apply div_nonneg _ (Nat.cast_nonneg _)
      have h := raw n w (γ := 0) (Nat.pos_of_ne_zero zm) (Or.inl rfl)
      simp only [zero_mul,mul_zero,add_zero] at h
      linarith
  have bud := increment_small T stat ν mn prob env low C K q hq pos
  apply (small_events V).mpr
  intro t ht ρ hρ
  obtain ⟨γ,hγ,win⟩ := shifted_gain ν mn prob env low stat he he1 hdim sub (ρ/2) (half_pos hρ)
  let δ := t*γ*Real.log 2
  have hδ : 0<δ := mul_pos (mul_pos ht hγ) (Real.log_pos one_lt_two)
  have small := (small_events _).mp bud δ hδ (ρ/2) (half_pos hρ)
  filter_upwards [(mul_width_atTop hq).eventually win,small,eventually_gt_atTop (0:ℕ)] with n hn hbad hn0
  obtain ⟨E,mE,hE⟩ := hn
  let D := (T^[K n]) ⁻¹' E
  let Z := {w | δ ≤ |increment T ν rad C K q n w|}
  have subset : {w | t ≤ |V n w|} ⊆ D ∪ Z := by
    intro w hw
    by_cases hD : w ∈ D
    · exact Or.inl hD
    right
    have hpos : 0 < q*n := Nat.mul_pos hq hn0
    have mr : 0 < ((q*n:ℕ):ℝ) := by exact_mod_cast hpos
    have bound := raw n w hpos (Or.inr ((hE (K n)).2 w hD))
    have nv : 0≤V n w := (prefix_high_bounds d p hb hlt hM hr hd _ _ _ _ _ (orbit T w)).1
    have hv : t≤V n w := by simpa only [Set.mem_ofPred_eq,abs_of_nonneg nv] using hw
    apply le_trans _ (le_abs_self (increment T ν rad C K q n w))
    apply (le_div_iff₀ mr).mpr
    calc
      δ*((q*n:ℕ):ℝ) = t*(γ*((q*n:ℕ):ℝ)*Real.log 2) := by dsimp [δ]; ring
      _ ≤ V n w*(γ*((q*n:ℕ):ℝ)*Real.log 2) := mul_le_mul_of_nonneg_right hv (mul_nonneg (mul_nonneg hγ.le mr.le) (Real.log_pos one_lt_two).le)
      _ ≤ _ := by linarith only [bound]
  have pe : P.real D < ρ/2 := (hE (K n)).1
  have pz : P.real Z < ρ/2 := hbad
  exact ((measureReal_mono subset).trans (measureReal_union_le D Z)).trans_lt (by linarith)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.rows_vanish
