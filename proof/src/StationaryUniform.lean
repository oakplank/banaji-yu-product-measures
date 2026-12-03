import StationaryStatistics
import UniformDeficit

/-! The expected ordinary component shortfall tends uniformly to zero per
dyadic level on an ergodic phase system. The phase window has no assumed
rate of concentration. The word choices conditional on the phase are independent. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)]
  [∀ u,MeasurableSingletonClass (A u)] (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

theorem uniform_loss {P : Measure Ω} [IsProbabilityMeasure P] (erg : Ergodic T P)
    {b M rad I r : ℝ} (hb : 0<b) (hlt : b<1) (hM : 0≤M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u w, |d u w| ≤ M) (hi : ∀ u w, info b (d u) (p u) w ≤ I)
    (mn : MeasurableLaw (law T d p b)) (me : Measurable fun u => binEntropy b (d u) (p u))
    (inte : Integrable (fun u => binEntropy b (d u) (p u)) P)
    (a K L : ℕ) (ha : 0<a) (hab : mesh a ≤ b) (hK : M/(1-b)+1 ≤ K) (hL : M/(1-b) ≤ L)
    (hrr : 0≤r) (slack : r*a+Real.log (2*(K:ℝ)+1) < ∫ u,binEntropy b (d u) (p u) ∂P) :
    ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ,
      (∫ w,loss (law T d p b w) rad (r*m) j m ∂P) ≤ (r*m)*ε := by
  let J := ∫ u,binEntropy b (d u) (p u) ∂P
  let C := 2*(K:ℝ)+1
  let δ := (J-r*a-Real.log C)/4
  let γ := J-r*a-Real.log C-2*δ
  let D := Real.exp (2*r*a)
  have hδ : 0<δ := by dsimp [δ,J,C]; linarith
  have hγ : 0<γ := by dsimp [γ,δ,J,C]; linarith
  intro ε hε
  have half := half_pos hε
  have sampled := (sampling_error (B := I) (V := 0) (C := 2*(L:ℝ)+1) (D := D) (δ := δ) hγ).eventually_lt_const half
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at sampled
  have rare := rare_loss (rad := rad) T d p erg hb hlt hM hd hi hδ half me inte
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (sampled.and rare)
  refine ⟨(k₀+2)*a,?_⟩
  intro m hm j
  let k := m/a-1
  have hdiv : k₀+2 ≤ m/a := (Nat.le_div_iff_mul_le ha).mpr hm
  have he : k+1 = m/a := by dsimp [k]; omega
  have hpos : 0<k := by omega
  have hk : 0<(k:ℝ) := by exact_mod_cast hpos
  have hlow : a*(k+1) ≤ m := by rw [he,Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hup : m < (k+2)*a := (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have realup : (m:ℝ) ≤ ((k:ℝ)+2)*(a:ℝ) := by exact_mod_cast hup.le
  have hrup := mul_le_mul_of_nonneg_left realup hrr
  obtain ⟨hrate,hrare⟩ := hk₀ k (by omega)
  obtain ⟨n,hn,hlo⟩ := window_cut hb hlt j
  have coeff : b^n*(M/(1-b)) ≤ L*mesh j :=
    (mul_le_mul hn hL (div_nonneg hM (sub_pos.mpr hlt).le) (by unfold mesh; positivity)).trans_eq (mul_comm ..)
  let t := Real.exp (-(r*m))
  have ht : 0<t := Real.exp_pos _
  have hR := mul_nonneg hrr (Nat.cast_nonneg (α := ℝ) m)
  have ht1 : t≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR)
  have hlog : -Real.log t = r*m := by simp [t]
  have exc := hrare n j m K L (k*δ) t (mul_pos hk hδ) ht ht1 hK coeff (window_fine hb hab hlow hlo)
  change P.real {w | (-Real.log t)*(k*(I/2)^2/(k*δ)^2+
    (2*(L:ℝ)+1)*(Real.exp (k*δ-k*(J-δ))*C^k)/t) < loss (law T d p b w) rad (-Real.log t) j m} < ε/2 at exc
  rw [hlog] at exc
  have bound (w : Ω) : 0≤loss (law T d p b w) rad (r*m) j m ∧ loss (law T d p b w) rad (r*m) j m ≤ r*m := by
    let pr : IsProbabilityMeasure (law T d p b w) := rule_prob b d p (orbit T w)
    exact loss_bounds (law T d p b w) (rule_bounded hb hlt hM hr d p hd (orbit T w)) hR j m
  have hc : 0<C := by dsimp [C]; positivity
  have cpow : C^k = Real.exp (k*Real.log C) := by rw [Real.exp_nat_mul,Real.exp_log hc]
  have expB : (Real.exp (k*δ-k*(J-δ))*C^k)/t ≤ D*Real.exp (-(k*γ)) := by
    rw [cpow,show t = Real.exp (-(r*m)) from rfl,← Real.exp_add,← Real.exp_sub,
      show D = Real.exp (2*r*a) from rfl,← Real.exp_add,Real.exp_le_exp]
    dsimp [γ]
    nlinarith [hrup]
  have scaled : (2*(L:ℝ)+1)*(Real.exp (k*δ-k*(J-δ))*C^k)/t ≤ (2*(L:ℝ)+1)*D*Real.exp (-(k*γ)) := by
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left expB (show 0≤2*(L:ℝ)+1 by positivity)
  have eq1 : k*(I/2)^2/(k*δ)^2 = ((I/2)^2/δ^2)/k := by field_simp [hk.ne',hδ.ne']
  have main := mean_le_of_exception P _ (loss_meas _ mn rad (r*m) j m) hR bound
    (mul_nonneg hR (add_nonneg (by positivity) (by positivity))) exc.le
  apply main.trans
  have er : k*(I/2)^2/(k*δ)^2+(2*(L:ℝ)+1)*(Real.exp (k*δ-k*(J-δ))*C^k)/t ≤ ε/2 :=
    (add_le_add eq1.le scaled).trans hrate.le
  linarith [mul_le_mul_of_nonneg_left er hR]

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.uniform_loss
