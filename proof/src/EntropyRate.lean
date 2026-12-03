import ObservedRate

/-! Bounds for the upper rate of the *mean* dyadic entropy. The quantity
is defined from the actual infinite scalar law for every Bernoulli model. -/
namespace BanajiYu.Components
open Finset MeasureTheory Prefix TailMass Filter
open scoped ENNReal BigOperators Topology
noncomputable section

private lemma card_cells (rad : ℝ) (j : ℕ) :
    ((cells rad j).card : ℝ) ≤ (2*(⌈rad⌉₊:ℝ)+1)*(2:ℝ)^j := by
  let K := ⌈rad⌉₊
  let q : ℕ := K*2^j
  have bound := Nat.le_ceil rad
  have h0 : -(q:ℤ) ≤ bin (mesh j) (-rad) := by
    apply Int.le_floor.mpr
    simp only [mesh,div_inv_eq_mul,Int.cast_neg,Int.cast_natCast]
    dsimp [q,K]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right bound (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)]
  have h1 : bin (mesh j) rad ≤ (q:ℤ) := by
    have le : rad / mesh j ≤ (q:ℝ) := by
      simp only [mesh,div_inv_eq_mul]
      dsimp [q,K]
      push_cast
      exact mul_le_mul_of_nonneg_right bound (pow_nonneg (by norm_num) _)
    simpa only [bin,Int.floor_natCast] using Int.floor_mono le
  have sub : cells rad j ⊆ Icc (-(q:ℤ)) (q:ℤ) := by
    intro i hi
    exact mem_Icc.mpr ⟨h0.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h1⟩
  have c : (Icc (-(q:ℤ)) (q:ℤ)).card = 2*q+1 := by rw [Int.card_Icc]; omega
  have count := Nat.cast_le (α := ℝ).mpr (card_le_card sub)
  rw [c] at count
  dsimp [q,K] at count
  push_cast at count
  nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)]

/-- Entropy is nonnegative; bounded support permits only O(2^j) distinct bins. -/
theorem mesh_envelope (ν : Measure ℝ) [IsProbabilityMeasure ν] (rad : ℝ) (j : ℕ) :
    0 ≤ meshH ν rad j ∧ meshH ν rad j ≤ j*Real.log 2 + Real.log (2*(⌈rad⌉₊:ℝ)+1)+1 := by
  classical
  let I := cells rad j
  let E := fun i : I => {x | bin (mesh j) x = i.val}
  let f := fun i => ν.real (E i)
  have hf (i) : 0 ≤ f i := measureReal_nonneg
  have htotal : ∑ i, f i ≤ 1 := by
    have dis : Set.PairwiseDisjoint (univ : Finset I) E := by
      intro i _ k _ he
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact he (Subtype.ext (hx.symm.trans hy))
    rw [show (∑ i, f i) = ν.real (⋃ i ∈ (univ : Finset I), E i) from
      (measureReal_biUnion_finset dis (fun _ _ => measurableSet_eq_fun
        ((measurable_id.div_const _).floor) measurable_const)).symm]
    exact measureReal_le_one
  refine ⟨sum_nonneg (fun _ _ => Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one),?_⟩
  let C := (2*(⌈rad⌉₊:ℝ)+1)*(2:ℝ)^j
  have h2 := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
  have hbase : 1 ≤ 2*(⌈rad⌉₊:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) ⌈rad⌉₊]
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hbase h2
  have hp := lt_of_lt_of_le zero_lt_one hC
  have per (i : I) : Real.negMulLog (f i) ≤ f i*Real.log C+C⁻¹ := by
    have h := Real.negMulLog_le_one_sub_self (mul_nonneg (hf i) hp.le)
    rw [Real.negMulLog_mul,show Real.negMulLog C = -C*Real.log C from rfl] at h
    apply (mul_le_mul_iff_of_pos_right hp).mp
    rw [add_mul,inv_mul_cancel₀ hp.ne']
    nlinarith [mul_nonneg (hf i) hp.le]
  have hsum := sum_le_sum (s := univ) (fun i _ => per i)
  simp only [sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] at hsum
  have count := card_cells rad j
  have hc : (I.card:ℝ)*C⁻¹ ≤ 1 := (div_le_one hp).mpr count
  have logc : Real.log C = j*Real.log 2 + Real.log (2*(⌈rad⌉₊:ℝ)+1) := by
    rw [show C = _ from rfl,Real.log_mul (lt_of_lt_of_le zero_lt_one hbase).ne' (by positivity),
      Real.log_pow,add_comm]
  change (∑ i, Real.negMulLog (f i)) ≤ _
  have tot := mul_le_mul_of_nonneg_right htotal (Real.log_nonneg hC)
  linarith

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

def rate (Q : PMF R) (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (rad : ℝ) :=
  limsup (fun j : ℕ => observed Q b d p rad j / j) atTop

omit [Fintype R] [MeasurableSingletonClass R] in
theorem observed_nonneg (Q : PMF R) (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (rad : ℝ) (j : ℕ) :
    0 ≤ observed Q b d p rad j := integral_nonneg fun ω => by
  let inst := rule_prob b d p ω
  exact (mesh_envelope _ _ _).1

theorem rate_bounds (Q : PMF R) (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (rad : ℝ) :
    0 ≤ rate Q b d p rad ∧ rate Q b d p rad ≤ Real.log 2 ∧
    (∀ s < rate Q b d p rad, ∃ᶠ j : ℕ in atTop, s < observed Q b d p rad j / j) ∧
    ∀ s > rate Q b d p rad, ∀ᶠ j : ℕ in atTop, observed Q b d p rad j / j < s := by
  let P := digitMeasure (fun _ : ℕ => Q)
  let H := observed Q b d p rad
  let C := Real.log (2*(⌈rad⌉₊:ℝ)+1)+1
  have nn (j : ℕ) : 0 ≤ H j / j := div_nonneg (observed_nonneg ..) (Nat.cast_nonneg j)
  have co : atTop.IsCoboundedUnder (· ≤ ·) (fun j : ℕ => H j / j) := isCoboundedUnder_le_of_le _ nn
  have h (j : ℕ) : H j ≤ j*Real.log 2+C := by
    have hpoint (ω : ℕ → R) : meshH (ruleLaw b d p ω) rad j ≤ j*Real.log 2+C := by
      let inst := rule_prob b d p ω
      simpa only [C,add_assoc] using (mesh_envelope (ruleLaw b d p ω) rad j).2
    calc
      _ ≤ ∫ _ : ℕ → R, j*Real.log 2+C ∂P := integral_mono (mesh_integrable ..) (integrable_const _) hpoint
      _ = _ := by simp
  have env : ∀ᶠ j : ℕ in atTop, H j/j ≤ Real.log 2 + C/j := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    apply (div_le_div_of_nonneg_right (h j) hj'.le).trans_eq
    rw [add_div,mul_div_cancel_left₀ _ hj'.ne']
  have lim : Tendsto (fun j : ℕ => Real.log 2+C/j) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C)
  have bdd : atTop.IsBoundedUnder (· ≤ ·) (fun j : ℕ => H j/j) := by
    apply isBoundedUnder_of_eventually_le (a := Real.log 2+1)
    filter_upwards [env,lim.eventually_lt_const (show Real.log 2 < Real.log 2+1 by linarith)] with j hr he
    exact hr.trans he.le
  have nonneg := le_limsup_of_frequently_le (Eventually.of_forall nn).frequently bdd
  have cap : limsup (fun j : ℕ => H j/j) atTop ≤ Real.log 2 := by
    apply le_of_forall_gt
    intro s hs
    obtain ⟨t,ht,hts⟩ := exists_between hs
    apply lt_of_le_of_lt _ hts
    apply limsSup_le_of_le co
    change ∀ᶠ j : ℕ in atTop, H j/j ≤ t
    filter_upwards [env,lim.eventually_lt_const ht] with j hr he
    exact hr.trans he.le
  exact ⟨nonneg,cap,fun _ hs => frequently_lt_of_lt_limsup co hs,fun _ hs => eventually_lt_of_limsup_lt hs bdd⟩

end
end BanajiYu.Components

#print axioms BanajiYu.Components.mesh_envelope
#print axioms BanajiYu.Components.rate_bounds
