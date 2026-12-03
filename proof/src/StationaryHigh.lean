import StationaryLevels

/-! The stationary estimate leaves few components above the upper entropy
rate on an individual tail, with any prescribed outer exceptional probability. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Ω → Measure ℝ) (mn : MeasurableLaw ν) (prob : ∀ w,IsProbabilityMeasure (ν w))
    {rad : ℝ} (env : ∀ w,∀ᵐ x ∂(ν w),|x| ≤ rad)

def LowerWindows (P : Measure Ω) (ν : Ω → Measure ℝ) (rad : ℝ) :=
  ∀ r : ℝ,0≤r → r < upperRate P ν rad → ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ,
    (∫ w,loss (ν w) rad (r*m) j m ∂P) ≤ (r*m)*ε

theorem block_windows {A : Ω → Type*} [∀ w,Fintype (A w)] [∀ w,MeasurableSpace (A w)] [∀ w,MeasurableSingletonClass (A w)]
    (T : Ω → Ω) (d : (w : Ω) → A w → ℝ) (p : (w : Ω) → PMF (A w)) (erg : ∀ N : ℕ,N≠0 → Ergodic (T^[N]) P)
    {b M rad : ℝ} (hb : 0<b) (hlt : b<1) (hM : 0≤M) (hr : M/(1-b) ≤ rad) (hd : ∀ w z,|d w z| ≤ M)
    (reg : BlockRegular T d p b) : LowerWindows P (law T d p b) rad := by
  intro r hrr hrα
  obtain ⟨s,hrs,hsa⟩ := exists_between hrα
  have bounds := obs_bounds (P := P) (law T d p b) reg.kernel (fun w => rule_prob b d p (orbit T w)) rad
  exact loss_from_observation T d p erg hb hlt hM hr hd reg hrr hrs (bounds.2.2.1 s hsa)

include prob env in
omit [IsProbabilityMeasure P] in
theorem near_loss (low : LowerWindows P ν rad) {δ : ℝ} (hδ : 0<δ) :
    let α := upperRate P ν rad
    let r := max 0 (α-δ)
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ, (∫ ω,loss (ν ω) rad (r*m) j m ∂P) ≤ δ*m := by
  let α := upperRate P ν rad
  let r := max 0 (α-δ)
  change ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ, (∫ ω, loss (ν ω) rad (r*m) j m
      ∂P) ≤ δ*m
  have hrr : 0 ≤ r := le_max_left .. 
  by_cases hz : r = 0
  · refine ⟨0,?_⟩
    intro m _ j
    rw [hz,zero_mul]
    have zero (ω : Ω) : loss (ν ω) rad 0 j m = 0 := by
      have h := @loss_bounds (ν ω) (prob ω) _ _ (env ω) (le_rfl : (0:ℝ) ≤ 0) j m
      exact le_antisymm h.2 h.1
    simp only [zero,integral_zero]
    positivity
  have rr : 0 < α-δ := by
    by_contra! hn
    exact hz (max_eq_left hn)
  have ra : r < α := by
    rw [show r = α-δ from max_eq_right rr.le]
    linarith
  have εpos : 0 < δ/(r+1) := div_pos hδ (by linarith)
  obtain ⟨k,hk⟩ := low r hrr ra _ εpos
  refine ⟨k,?_⟩
  intro m hm j
  apply (hk m hm j).trans
  have rat : r*(δ/(r+1)) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < r+1 by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right rat (Nat.cast_nonneg m)]

include mn prob env in
theorem high_vanish (low : LowerWindows P ν rad) {u : ℝ} (hu : upperRate P ν rad < u) :
    ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ range n, ∫ ω,upperMass (ν ω) rad (u*m) j m ∂P)/n < η := by
  let α := upperRate P ν rad
  let H := observation P ν rad
  have bounds := obs_bounds (P := P) ν mn prob rad
  have hα : 0 ≤ α := bounds.1
  change α < u at hu
  intro η hη
  let δ := η*(u-α)/8
  have hδ : 0 < δ := div_pos (mul_pos hη (sub_pos.mpr hu)) (by norm_num)
  let r := max 0 (α-δ)
  have r0 : 0 ≤ r := le_max_left .. 
  have ra : r ≤ α := max_le hα (by linarith)
  have ar : α-δ ≤ r := le_max_right ..
  obtain ⟨m₀,hdef⟩ := near_loss ν prob env low hδ
  have big := bounds.2.2.2 (α+δ) (lt_add_of_pos_right α hδ)
  obtain ⟨t,ht⟩ := eventually_atTop.mp big
  refine ⟨m₀+1,?_⟩
  intro m hm
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have cn := (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually_gt_atTop (m*(α+δ))
  filter_upwards [eventually_ge_atTop t,eventually_gt_atTop (0:ℕ),cn] with n hn hn0 htail
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn0
  change m*(α+δ) < n*δ at htail
  let X := ∑ j ∈ range n, ∫ ω, upperMass (ν ω) rad (u*m) j m ∂P
  have main : X*(u*m-r*m) ≤ (∑ v ∈ range m,(H (n+v)-H v))-n*(r*m)+n*(δ*m) := by
    apply weighted_upper ν mn prob env (mul_nonneg r0 hmp.le) (mul_lt_mul_of_pos_right (ra.trans_lt hu) hmp)
    exact fun j _ => hdef m (by omega) j
  have hsum : (∑ v ∈ range m,(H (n+v)-H v)) ≤ m*((n+m:ℕ):ℝ)*(α+δ) := by
    calc
      _ ≤ ∑ _v ∈ range m, ((n+m:ℕ):ℝ)*(α+δ) := by
        apply sum_le_sum
        intro v hv
        have hn' : 0 < ((n+v:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n+v)
        have point := (div_lt_iff₀ hn').mp (ht (n+v) (by omega))
        have vm : ((n+v:ℕ):ℝ) ≤ ((n+m:ℕ):ℝ) := by exact_mod_cast (by have := mem_range.mp hv; omega : n+v ≤ n+m)
        have top := mul_le_mul_of_nonneg_right vm (add_nonneg hα hδ.le)
        have nn : 0 ≤ H v := obs_nonneg ν prob rad v
        change H (n+v) < _ at point
        linarith
      _ = _ := by simp [mul_assoc]
  push_cast at hsum
  have upper : X*(u*m-r*m) ≤ n*m*(α+3*δ-r) := by
    nlinarith [mul_le_mul_of_nonneg_left htail.le hmp.le]
  have small : α+3*δ-r < η*(u-r) := by
    have mult := mul_le_mul_of_nonneg_left (sub_le_sub_left ra u) hη.le
    dsimp [δ] at *
    nlinarith
  have strict := upper.trans_lt (mul_lt_mul_of_pos_left small (mul_pos hnp hmp))
  have out : X*((u-r)*m) < (η*n)*((u-r)*m) := by
    calc
      _ = X*(u*m-r*m) := by ring
      _ < _ := strict
      _ = _ := by ring
  apply (div_lt_iff₀ hnp).mpr
  exact lt_of_mul_lt_mul_right out (mul_nonneg (sub_nonneg.mpr (ra.trans hu.le)) hmp.le)

include mn prob env in
theorem random_components (low : LowerWindows P ν rad) {u : ℝ} (hu : upperRate P ν rad < u)
    (η δ : ℝ) (hη : 0<η) (hδ : 0<δ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop,
    P.real {ω | η ≤ (∑ j ∈ range n,upperMass (ν ω) rad (u*m) j m)/n} < δ := by
  classical
  obtain ⟨m₀,hm₀⟩ := high_vanish ν mn prob env low hu (η*δ) (mul_pos hη hδ)
  refine ⟨m₀,?_⟩
  intro m hm
  filter_upwards [hm₀ m hm] with n hn
  let g := fun j ω => upperMass (ν ω) rad (u*m) j m
  let f := fun ω => (∑ j ∈ range n,g j ω)/(n:ℝ)
  have ht (j) : Integrable (g j) P := upper_int ν mn prob rad (u*m) j m
  have mf : Integrable f P := (integrable_finsetSum _ fun j _ => ht j).div_const (n:ℝ)
  have nng (j ω) : 0 ≤ g j ω := by
    apply sum_nonneg
    intro i _
    split_ifs
    · exact sum_nonneg (fun _ _ => measureReal_nonneg)
    · exact le_rfl
  have nn : 0 ≤ᵐ[P] f := Filter.Eventually.of_forall fun ω =>
    div_nonneg (sum_nonneg (fun j _ => nng j ω)) (Nat.cast_nonneg _)
  have tail := mul_meas_ge_le_integral_of_nonneg nn mf η
  change η*P.real {w | η ≤ f w} ≤ (∫ ω, (∑ j ∈ range n,g j ω)/(n:ℝ) ∂P) at tail
  rw [integral_div,integral_finsetSum _ (fun j _ => ht j)] at tail
  exact (mul_lt_mul_iff_right₀ hη).mp (tail.trans_lt hn)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.block_windows
#print axioms BanajiYu.Stationary.random_components
