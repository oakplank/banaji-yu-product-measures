import Mathlib

/-! Choose the empty-chunk allowance before the chunk size. The cost of a
free integer transition grows at most exponentially in that size. -/
namespace BanajiYu.Signed.Peaks
open Finset Filter
open scoped Topology BigOperators
noncomputable section

def roundBudget (K h : ℕ) := K^(2*h)+2
def codeBase (K : ℕ) := 7*K^2

theorem transition_card (K h : ℕ) (hK : 1≤K) (hh : 0<h) :
    (Icc (-(roundBudget K h : ℤ)) (roundBudget K h)).card ≤ (codeBase K)^h := by
  have eqn : (Icc (-(roundBudget K h : ℤ)) (roundBudget K h)).card=2*roundBudget K h+1 := by
    rw [Int.card_Icc]; omega
  rw [eqn,roundBudget,codeBase,mul_pow,← pow_mul]
  have seven : 7 ≤ (7:ℕ)^h := by simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1≤(7:ℕ)) (show 1≤h by omega)
  have pos : 1 ≤ K^(2*h) := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_right (K^(2*h)) seven]

theorem roundBudget_bounds {ρ : ℝ} (hp : 0<ρ) {K : ℕ} (hK : ρ⁻¹ ≤ (K:ℝ)) (h : ℕ) :
    (ρ^(2*h))⁻¹+2 ≤ 2*(roundBudget K h:ℝ) := by
  have p := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hK (2*h)
  rw [inv_pow] at p
  simp only [roundBudget,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  linarith [show 0 ≤ (K:ℝ)^(2*h) by positivity]

theorem choose_rate (D : ℕ) (hD : 1 < D) {p ε : ℝ} (hp : 0≤p) (hu : p<1) (he : 0<ε) :
    ∃ (κ : ℝ) (h : ℕ),0<κ ∧ κ≤1/8 ∧ 0<h ∧ p^h≤κ/4 ∧
      Real.log 2+4*κ*(h:ℝ)*Real.log D ≤ ε*h := by
  have dpos : 0<Real.log D := Real.log_pos (by exact_mod_cast hD)
  let κ := min (1/16:ℝ) (ε/(8*Real.log D))
  have kp : 0<κ := lt_min (by norm_num) (div_pos he (by positivity))
  have kh : κ≤1/8 := (min_le_left _ _).trans (by norm_num)
  have budget := (le_div_iff₀ (show 0<8*Real.log D by positivity)).mp (min_le_right (1/16:ℝ) (ε/(8*Real.log D)))
  obtain ⟨m,hm⟩ := exists_nat_gt (2*Real.log 2/ε)
  have plim := tendsto_pow_atTop_nhds_zero_of_lt_one hp hu
  obtain ⟨h,h1,h2,h3⟩ := ((plim.eventually_lt_const (by positivity : 0<κ/4)).and
    ((eventually_ge_atTop m).and (eventually_gt_atTop (0:ℕ)))).exists
  have hb : 2*Real.log 2 ≤ (h:ℝ)*ε := ((div_le_iff₀ he).mp hm.le).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) he.le)
  change κ*(8*Real.log D) ≤ ε at budget
  exact ⟨κ,h,kp,kh,h3,h1.le,by nlinarith only [hb,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg h)]⟩

theorem count_budget {h L q r e D : ℕ} {κ ε : ℝ} (hD : 1 ≤ D) (card : e≤D^h)
    (miss : (q:ℝ) ≤ κ*L) (bad : (r:ℝ) ≤ κ*L)
    (budget : Real.log 2+4*κ*(h:ℝ)*Real.log D ≤ ε*h) :
    ((2^L*e^(2*(q+r)):ℕ):ℝ) ≤ Real.exp (ε*h*L) := by
  have dp : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have dlog : 0≤Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have base : (e:ℝ) ≤ (D:ℝ)^h := by exact_mod_cast card
  have exponent : (2*(q+r):ℝ) ≤ 4*κ*L := by linarith
  push_cast
  calc
    _ ≤ (2:ℝ)^L*((D:ℝ)^h)^(2*(q+r)) := by gcongr
    _ = Real.exp ((L:ℝ)*Real.log 2+(2*((q:ℝ)+r))*((h:ℝ)*Real.log D)) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : 0<(2:ℝ))]
      congr 1
      have eqn (m : ℕ) : (D:ℝ)^m=Real.exp ((m:ℝ)*Real.log D) := by rw [Real.exp_nat_mul,Real.exp_log dp]
      rw [← pow_mul,eqn]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right exponent (mul_nonneg (Nat.cast_nonneg h) dlog),
        mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg L)])

theorem cosine_threshold {η κ : ℝ} (hp : 0<η) (hu : η<1/2) (hk : 0<κ) :
    ∃ c > (0:ℝ),∀ L : ℕ,Real.cos (η*Real.pi)^(⌊κ*L⌋₊+1) ≤ Real.exp (-c*L) := by
  have angle : 0 < η*Real.pi := mul_pos hp Real.pi_pos
  have half : η*Real.pi < Real.pi/2 := by nlinarith [mul_lt_mul_of_pos_right hu Real.pi_pos]
  have cp := Real.cos_pos_of_mem_Ioo (show η*Real.pi ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],half⟩)
  have cl : Real.cos (η*Real.pi) < 1 := by
    have h := Real.strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show η*Real.pi ∈ Set.Icc 0 Real.pi from ⟨angle.le,by linarith [Real.pi_pos]⟩) angle
    simpa only [Real.cos_zero] using h
  have lc : Real.log (Real.cos (η*Real.pi))<0 := Real.log_neg cp cl
  refine ⟨-(κ*Real.log (Real.cos (η*Real.pi))),neg_pos.mpr (mul_neg_of_pos_of_neg hk lc),?_⟩
  intro L
  have lt := Nat.lt_floor_add_one (κ*L)
  calc
    _ = Real.exp ((⌊κ*L⌋₊+1:ℕ)*Real.log (Real.cos (η*Real.pi))) := by rw [Real.exp_nat_mul,Real.exp_log cp]
    _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; nlinarith only [mul_le_mul_of_nonpos_right lt.le lc.le])

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.choose_rate
#print axioms BanajiYu.Signed.Peaks.count_budget
#print axioms BanajiYu.Signed.Peaks.cosine_threshold
