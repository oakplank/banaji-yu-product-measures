import MeanComponents

/-! The expected mass of ordinary dyadic components above a threshold.
All integrals use the selected rule law and its actual scalar distribution. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ r,Fintype (A r)] [∀ r,MeasurableSpace (A r)] [∀ r,MeasurableSingletonClass (A r)]

def upperMass (ν : Measure ℝ) (rad U : ℝ) (j m : ℕ) : ℝ := by
  classical
  let P := table ν (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  exact ∑ i, if U ≤ entropy P i then row P i else 0

lemma integrable_of_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {C : ℝ} (mf : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    Integrable f μ := Integrable.of_bound mf.aestronglyMeasurable C (Filter.Eventually.of_forall
      fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2)

theorem upper_integrable (μ : Measure (ℕ → R)) [IsFiniteMeasure μ]
    (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (rad U : ℝ) (j m : ℕ) :
    Integrable (fun ω => upperMass (ruleLaw b d p ω) rad U j m) μ := by
  classical
  let P := fun ω => table (ruleLaw b d p ω) (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  have mp (i v) : Measurable (fun ω => P ω i v) := measurable_table ..
  have mr (i) : Measurable (fun ω => row (P ω) i) := univ.measurable_fun_sum fun v _ => mp i v
  have me (i) : Measurable (fun ω => entropy (P ω) i) := univ.measurable_fun_sum fun v _ =>
    Real.continuous_negMulLog.measurable.comp ((mp i v).div (mr i))
  apply integrable_finsetSum
  intro i _
  have h : Integrable (fun ω => row (P ω) i) μ := by
    apply integrable_finsetSum
    intro v _
    apply integrable_of_range (mp i v) (C := 1)
    intro ω
    let inst := rule_prob b d p ω
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  exact h.indicator (measurableSet_le measurable_const (me i))

theorem mesh_integrable (μ : Measure (ℕ → R)) [IsFiniteMeasure μ]
    (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (rad : ℝ) (j : ℕ) :
    Integrable (fun ω => meshH (ruleLaw b d p ω) rad j) μ := by
  apply integrable_finsetSum
  intro i _
  let f := fun ω => (ruleLaw b d p ω).real {x | bin (mesh j) x = i.val}
  have mf : Measurable f := (measurable_rule_mass b d p
    (measurableSet_eq_fun ((measurable_id.div_const (mesh j)).floor) measurable_const)).ennreal_toReal
  apply integrable_of_range (Real.continuous_negMulLog.measurable.comp mf) (C := 1)
  intro ω
  let inst := rule_prob b d p ω
  have ht : f ω ≤ 1 := measureReal_le_one
  exact ⟨Real.negMulLog_nonneg measureReal_nonneg ht,(Real.negMulLog_le_one_sub_self measureReal_nonneg).trans
    (sub_le_self _ measureReal_nonneg)⟩

/-- A per-level lower entropy estimate and the entropy growth between the two
boundaries give an upper bound for the expected mass of high-entropy components. -/
theorem mean_upper (μ : Measure (ℕ → R)) [IsProbabilityMeasure μ]
    (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    {b M rad L U err : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ r a, |d r a| ≤ M) (hL : 0 ≤ L) (hU : L < U) (n m : ℕ)
    (loss : ∀ j < n, ∫ ω, deficit b d p rad L j m ω ∂μ ≤ err) :
    (∑ j ∈ range n, ∫ ω, upperMass (ruleLaw b d p ω) rad U j m ∂μ)*(U-L) ≤
      (∑ v ∈ range m, ((∫ ω, meshH (ruleLaw b d p ω) rad (n+v) ∂μ) -
        ∫ ω, meshH (ruleLaw b d p ω) rad v ∂μ)) - n*L + n*err := by
  classical
  let top := fun j ω => upperMass (ruleLaw b d p ω) rad U j m
  let H := fun j ω => meshH (ruleLaw b d p ω) rad j
  let D := fun j ω => deficit b d p rad L j m ω
  have it (j) : Integrable (top j) μ := upper_integrable ..
  have ih (j) : Integrable (H j) μ := mesh_integrable ..
  have idf (j) : Integrable (D j) μ :=
    integrable_of_range (measurable_deficit ..) (deficit_bounds hb hlt hM hr d p hd hL j m)
  have ib (v) : Integrable (fun ω => H (n+v) ω-H v ω) μ := (ih _).sub (ih _)
  have h (ω) : (∑ j ∈ range n, top j ω)*(U-L) ≤
      (∑ v ∈ range m, (H (n+v) ω - H v ω))-n*L+(∑ j ∈ range n, D j ω) := by
    let inst := rule_prob b d p ω
    simpa only [top,H,D,upperMass,deficit,sum_filter] using
      high_component_mass (ruleLaw b d p ω) rad (rule_bounded hb hlt hM hr d p hd ω) n m hU
  have main := integral_mono ((integrable_finsetSum _ fun j _ => it j).mul_const (U-L))
    (((integrable_finsetSum _ fun v _ => ib v).sub (integrable_const (n*L))).add
      (integrable_finsetSum _ fun j _ => idf j)) h
  change (∫ ω, (∑ j ∈ range n, top j ω)*(U-L) ∂μ) ≤
    ∫ ω, ((∑ v ∈ range m, (H (n+v) ω-H v ω))-n*L)+(∑ j ∈ range n, D j ω) ∂μ at main
  have isub : Integrable (fun ω => (∑ v ∈ range m, (H (n+v) ω-H v ω))-n*L) μ :=
    (integrable_finsetSum _ fun v _ => ib v).sub (integrable_const _)
  rw [integral_mul_const,integral_finsetSum _ (fun j _ => it j),
    integral_add isub
      (integrable_finsetSum _ fun j _ => idf j),
    integral_sub (integrable_finsetSum _ fun v _ => ib v) (integrable_const _),
    integral_finsetSum _ (fun v _ => ib v),integral_finsetSum _ (fun j _ => idf j)] at main
  simp only [integral_sub (ih _) (ih _),integral_const,probReal_univ,one_smul] at main
  have den : (∑ j ∈ range n, ∫ ω, D j ω ∂μ) ≤ n*err := by
    calc
      _ ≤ ∑ _j ∈ range n, err := sum_le_sum fun j hj => loss j (mem_range.mp hj)
      _ = _ := by simp
  exact main.trans (add_le_add le_rfl den)

/-- Finite-scale upper bound for the retained Bernoulli model, simultaneously
at all starting levels. The two boundary terms use its infinite scalar law. -/
theorem bernoulli_upper (Q : PMF R) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    {b M B V c z rad t U : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ r a, |d r a| ≤ M) (hi : ∀ r a, info b (d r) (p r) a ≤ B)
    (hv : ∀ r, |binEntropy b (d r) (p r)| ≤ V) (hc : 0 < c) (hz : 0 < z)
    (n m k K L : ℕ) (cut : ℕ → ℕ) (hK : M/(1-b)+1 ≤ K)
    (hL : ∀ j < n, b^(cut j)*(M/(1-b)) ≤ L*mesh j)
    (hf : ∀ j < n, mesh (j+m) ≤ b^(cut j)*b^k) (ht : 0 < t) (ht1 : t ≤ 1) (hU : -Real.log t < U) :
    let μ := digitMeasure (fun _ : ℕ => Q)
    let J := ∑ r, (Q r).toReal * binEntropy b (d r) (p r)
    let err := (-Real.log t)*(k*(B/2)^2/c^2 + (2*(L:ℝ)+1)*
      (Real.exp (c+z-k*J)*(2*(K:ℝ)+1)^k)/t + k*V^2/z^2)
    (∑ j ∈ range n, ∫ ω, upperMass (ruleLaw b d p ω) rad U j m ∂μ)*(U-(-Real.log t)) ≤
      (∑ v ∈ range m, ((∫ ω, meshH (ruleLaw b d p ω) rad (n+v) ∂μ) -
        ∫ ω, meshH (ruleLaw b d p ω) rad v ∂μ)) - n*(-Real.log t) + n*err := by
  apply mean_upper _ d p hb hlt hM hr hd (neg_nonneg.mpr (Real.log_nonpos ht.le ht1)) hU
  intro j hj
  exact mean_deficit Q d p hb hlt hM hr hd hi hv hc hz j m (cut j) k K L hK (hL j hj) (hf j hj) ht ht1

end
end BanajiYu.Components

#print axioms BanajiYu.Components.mean_upper
#print axioms BanajiYu.Components.bernoulli_upper
