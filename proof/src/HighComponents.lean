import EntropyRate

/-! In every Bernoulli scalar model, the joint mass of ordinary components
above the original upper entropy rate tends to zero. Take first a large
component width, then a long interval of starting levels. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators Topology
noncomputable section

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

theorem near_rate_deficit (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad δ : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (hδ : 0 < δ) :
    let α := rate Q b d p rad
    let r := max 0 (α-δ)
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ, (∫ ω, deficit b d p rad (r*m) j m ω
      ∂(digitMeasure (fun _ : ℕ => Q))) ≤ δ*m := by
  let α := rate Q b d p rad
  let r := max 0 (α-δ)
  change ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ, (∫ ω, deficit b d p rad (r*m) j m ω
      ∂(digitMeasure (fun _ : ℕ => Q))) ≤ δ*m
  have hrr : 0 ≤ r := le_max_left .. 
  by_cases hz : r = 0
  · refine ⟨0,?_⟩
    intro m _ j
    rw [hz,zero_mul]
    have zero (ω : ℕ → R) : deficit b d p rad 0 j m ω = 0 := by
      have h := deficit_bounds hb hlt hM hr d p hd le_rfl j m ω
      exact le_antisymm h.2 h.1
    simp only [zero,integral_zero]
    positivity
  have rr : 0 < α-δ := by
    by_contra! hn
    exact hz (max_eq_left hn)
  have ra : r < α := by
    rw [show r = α-δ from max_eq_right rr.le]
    linarith
  obtain ⟨s,hrs,hsa⟩ := exists_between ra
  have often := (rate_bounds Q b d p rad).2.2.1 s hsa
  have εpos : 0 < δ/(r+1) := div_pos hδ (by linarith)
  obtain ⟨k,hk⟩ := deficit_from_observed_rate Q d p hb hlt hM hr hd hrr hrs often _ εpos
  refine ⟨k,?_⟩
  intro m hm j
  apply (hk m hm j).trans
  have rat : r*(δ/(r+1)) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < r+1 by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right rat (Nat.cast_nonneg m)]

/-- For any threshold u strictly above the upper rate of the actual infinite
laws, the mean fraction of high-entropy ordinary components is arbitrarily
small at all sufficiently large widths m and then all sufficiently long
level ranges n. Rates are in nats per dyadic level. -/
theorem high_components_vanish (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad u : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ v x, |d v x| ≤ M) (hu : rate Q b d p rad < u) :
    ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ range n, ∫ ω, upperMass (ruleLaw b d p ω) rad (u*m) j m
        ∂(digitMeasure (fun _ : ℕ => Q))) / n < η := by
  let α := rate Q b d p rad
  let P := digitMeasure (fun _ : ℕ => Q)
  let H := observed Q b d p rad
  have bounds := rate_bounds Q b d p rad
  have hα : 0 ≤ α := bounds.1
  change α < u at hu
  intro η hη
  let δ := η*(u-α)/8
  have hδ : 0 < δ := div_pos (mul_pos hη (sub_pos.mpr hu)) (by norm_num)
  let r := max 0 (α-δ)
  have r0 : 0 ≤ r := le_max_left .. 
  have ra : r ≤ α := max_le hα (by linarith)
  have ar : α-δ ≤ r := le_max_right ..
  obtain ⟨m₀,hdef⟩ := near_rate_deficit Q d p hb hlt hM hr hd hδ
  have big := bounds.2.2.2 (α+δ) (lt_add_of_pos_right α hδ)
  obtain ⟨t,ht⟩ := eventually_atTop.mp big
  refine ⟨m₀+1,?_⟩
  intro m hm
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have cn := (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually_gt_atTop (m*(α+δ))
  filter_upwards [eventually_ge_atTop t,eventually_gt_atTop (0:ℕ),cn] with n hn hn0 htail
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn0
  change m*(α+δ) < n*δ at htail
  let X := ∑ j ∈ range n, ∫ ω, upperMass (ruleLaw b d p ω) rad (u*m) j m ∂P
  have main : X*(u*m-r*m) ≤ (∑ v ∈ range m,(H (n+v)-H v))-n*(r*m)+n*(δ*m) := by
    apply mean_upper P d p hb hlt hM hr hd (mul_nonneg r0 hmp.le) (mul_lt_mul_of_pos_right (ra.trans_lt hu) hmp)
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
        have nn : 0 ≤ H v := observed_nonneg ..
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

/-- With arbitrarily large prescribed selection probability, the *individual*
random tail has small high-component mass averaged over levels. The complement
uses a weak inequality, as required by a strict low-entropy test. -/
theorem random_tail_components (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad u : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ v x, |d v x| ≤ M) (hu : rate Q b d p rad < u) (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop, (digitMeasure (fun _ : ℕ => Q)).real
      {ω | η ≤ (∑ j ∈ range n, upperMass (ruleLaw b d p ω) rad (u*m) j m)/n} < δ := by
  classical
  let P := digitMeasure (fun _ : ℕ => Q)
  obtain ⟨m₀,hm₀⟩ := high_components_vanish Q d p hb hlt hM hr hd hu (η*δ) (mul_pos hη hδ)
  refine ⟨m₀,?_⟩
  intro m hm
  filter_upwards [hm₀ m hm] with n hn
  let g := fun j ω => upperMass (ruleLaw b d p ω) rad (u*m) j m
  let f := fun ω => (∑ j ∈ range n,g j ω)/(n:ℝ)
  have ht (j) : Integrable (g j) P := upper_integrable ..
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
end BanajiYu.Components

#print axioms BanajiYu.Components.high_components_vanish
#print axioms BanajiYu.Components.random_tail_components
