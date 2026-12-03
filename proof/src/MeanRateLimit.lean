import HighComponents

/-! Concentration in mean of the observed entropy on an iid rule path.
At coarse level zero, the weighted component deficit bounds the total loss.
All entropies are in nats. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem mesh_lower_deviation (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad L : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (m : ℕ) (ω : ℕ → R) :
    L - meshH (ruleLaw b d p ω) rad m ≤ deficit b d p rad L 0 m ω := by
  let ν := ruleLaw b d p ω
  let inst := rule_prob b d p ω
  have env := rule_bounded hb hlt hM hr d p hd ω
  let P := table ν (mesh 0) (mesh (0+m)) (cells rad 0) (cells rad (0+m))
  have chain : (∑ i, row P i * entropy P i) = meshH ν rad m - meshH ν rad 0 := by
    simpa only [Nat.zero_add,P,ν] using mesh_chain ν rad env 0 m
  have total : (∑ i, row P i) = 1 := rows_total ν rad env 0 m
  calc
    _ ≤ L - (meshH ν rad m - meshH ν rad 0) := by linarith [(mesh_envelope ν rad 0).1]
    _ = ∑ i, row P i * (L - entropy P i) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul,total,one_mul,chain]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right ..)
      (sum_nonneg fun _ _ => measureReal_nonneg)

/-- Mean absolute error of the normalized observed entropy tends to zero.
The comparison point is the upper rate of these same infinite laws. -/
theorem mean_abs_rate (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) :
    let α := rate Q b d p rad
    let μ := digitMeasure (fun _ : ℕ => Q)
    Tendsto (fun m : ℕ => (∫ ω, |meshH (ruleLaw b d p ω) rad m - α*m| ∂μ)/m) atTop (𝓝 0) := by
  let α := rate Q b d p rad
  let μ := digitMeasure (fun _ : ℕ => Q)
  let H := fun m ω => meshH (ruleLaw b d p ω) rad m
  change Tendsto (fun m : ℕ => (∫ ω, |H m ω-α*m| ∂μ)/m) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro t ht
  let δ := t/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let r := max 0 (α-δ)
  obtain ⟨m₀,hd₀⟩ := near_rate_deficit Q d p hb hlt hM hr hd hδ
  have upper := (rate_bounds Q b d p rad).2.2.2 (α+δ) (lt_add_of_pos_right _ hδ)
  filter_upwards [upper,eventually_ge_atTop m₀,eventually_gt_atTop (0:ℕ)] with m hm hmin hmpos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  let D := deficit b d p rad (r*m) 0 m
  have hL : 0 ≤ r*m := mul_nonneg (le_max_left ..) hm'.le
  have hi : Integrable (H m) μ := mesh_integrable ..
  have di : Integrable D μ := integrable_of_range (measurable_deficit ..) (deficit_bounds hb hlt hM hr d p hd hL 0 m)
  have down (ω) : α*m-H m ω ≤ δ*m+D ω := by
    have h := mesh_lower_deviation (L := r*m) d p hb hlt hM hr hd m ω
    have a := mul_le_mul_of_nonneg_right (show α-δ ≤ r from le_max_right ..) hm'.le
    change r*m-H m ω ≤ D ω at h
    linarith
  have bound (ω) : |H m ω-α*m| ≤ H m ω-α*m + 2*(δ*m+D ω) := by
    have d0 := (deficit_bounds hb hlt hM hr d p hd hL 0 m ω).1
    change 0 ≤ D ω at d0
    exact abs_le.mpr ⟨by linarith [down ω],by linarith [mul_nonneg hδ.le hm'.le]⟩
  have lhs := (hi.sub (integrable_const (α*m))).abs
  have rhs := (hi.sub (integrable_const (α*m))).add (((integrable_const (δ*m)).add di).const_mul 2)
  have h := integral_mono lhs rhs bound
  change (∫ ω, |H m ω-α*m| ∂μ) ≤ ∫ ω, (H m ω-α*m)+2*(δ*m+D ω) ∂μ at h
  have ia : Integrable (fun ω => H m ω-α*m) μ := hi.sub (integrable_const _)
  have ib : Integrable (fun ω => 2*(δ*m+D ω)) μ := ((integrable_const _).add di).const_mul 2
  rw [integral_add ia ib,integral_sub hi (integrable_const (α*m)),integral_const_mul (2:ℝ) (fun ω => δ*m+D ω),
    integral_add (integrable_const (δ*m)) di] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have loss : (∫ ω, D ω ∂μ) ≤ δ*m := hd₀ m hmin 0
  have hobs : (∫ ω, H m ω ∂μ) < (α+δ)*m := (div_lt_iff₀ hm').mp hm
  have nn : 0 ≤ (∫ ω, |H m ω-α*m| ∂μ)/(m:ℝ) := div_nonneg (integral_nonneg fun _ => abs_nonneg _) hm'.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  apply (div_lt_iff₀ hm').mpr
  dsimp [δ] at *
  nlinarith [mul_pos ht hm']

/-- The limsup in the definition of the scalar rate is an actual limit. -/
theorem observed_rate_limit (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) :
    Tendsto (fun m : ℕ => observed Q b d p rad m / m) atTop (𝓝 (rate Q b d p rad)) := by
  let α := rate Q b d p rad
  let μ := digitMeasure (fun _ : ℕ => Q)
  let H := fun m ω => meshH (ruleLaw b d p ω) rad m
  have lim := mean_abs_rate Q d p hb hlt hM hr hd
  apply Metric.tendsto_nhds.mpr
  intro t ht
  filter_upwards [lim.eventually_lt_const ht,eventually_gt_atTop (0:ℕ)] with m hm hmpos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hi : Integrable (H m) μ := mesh_integrable ..
  have h : |∫ ω, H m ω-α*m ∂μ| ≤ ∫ ω, |H m ω-α*m| ∂μ := abs_integral_le_integral_abs
  rw [integral_sub hi (integrable_const (α*m))] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [Real.dist_eq]
  change |(∫ ω, H m ω ∂μ)/m-α| < t
  rw [show (∫ ω, H m ω ∂μ)/m-α = ((∫ ω, H m ω ∂μ)-α*m)/m by field_simp,abs_div,abs_of_pos hm']
  exact (div_le_div_of_nonneg_right h hm'.le).trans_lt hm

end
end BanajiYu.Components

#print axioms BanajiYu.Components.mesh_lower_deviation
#print axioms BanajiYu.Components.mean_abs_rate
#print axioms BanajiYu.Components.observed_rate_limit
