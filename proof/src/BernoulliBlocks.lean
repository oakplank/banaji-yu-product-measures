import BlockObservation

/-! Block the rule process and digit laws together. Compare the expected
bin entropy of the first macroblock with the actual scalar mesh entropy. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ r,Fintype (A r)] [∀ r,MeasurableSpace (A r)] [∀ r,MeasurableSingletonClass (A r)]

abbrev RuleBlock (N : ℕ) (R : Type*) := Fin N → R
abbrev Letters (A : R → Type*) {N : ℕ} (v : RuleBlock N R) := (i : Fin N) → A (v i)
def grouped (N : ℕ) (ω : ℕ → R) (j : ℕ) (i : Fin N) := ω (j*N+i)
def groupQ (N : ℕ) (Q : PMF R) := wordLaw (fun _ : Fin N => Q)
def groupD (N : ℕ) (b : ℝ) (d : (r : R) → A r → ℝ) (v : RuleBlock N R) (z : Letters A v) :=
  ∑ i : Fin N, b^i.val*d (v i) (z i)
def groupP (N : ℕ) (p : (r : R) → PMF (A r)) (v : RuleBlock N R) :=
  wordLaw (fun i : Fin N => p (v i))

/-- Blocking the rule path gives independent words with the actual product weights. -/
theorem grouped_rule_law (N : ℕ) [NeZero N] (Q : PMF R) :
    (digitMeasure (fun _ : ℕ => Q)).map (grouped N) = digitMeasure (fun _ : ℕ => groupQ N Q) :=
  blocks_law N _

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
/-- The conditional infinite scalar law agrees for each input path. -/
theorem grouped_rule_scalar (N : ℕ) [NeZero N] {b M : ℝ} (hb : 0 < b) (hlt : b < 1)
    (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (hd : ∀ r a, |d r a| ≤ M) (ω : ℕ → R) :
    ruleLaw b d p ω = ruleLaw (b^N) (groupD N b d) (groupP N p) (grouped N ω) :=
  blocked_scalar_law N hb hlt _ _ (fun _ => hd _)

theorem regroup_integral (N : ℕ) [NeZero N] (Q : PMF R) {b M : ℝ} (hb : 0 < b) (hlt : b < 1)
    (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (hd : ∀ r a, |d r a| ≤ M) (F : Measure ℝ → ℝ)
    (mF : Measurable fun v => F (ruleLaw (b^N) (groupD N b d) (groupP N p) v)) :
    (∫ ω, F (ruleLaw b d p ω) ∂(digitMeasure (fun _ : ℕ => Q))) =
      ∫ v, F (ruleLaw (b^N) (groupD N b d) (groupP N p) v) ∂(digitMeasure (fun _ : ℕ => groupQ N Q)) := by
  have mg : Measurable (grouped N (R := R)) := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (j*N+i)
  rw [← grouped_rule_law,integral_map mg.aemeasurable mF.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => congrArg F (grouped_rule_scalar N hb hlt d p hd w))

private theorem observed_mean (Q : PMF R) {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M)
    (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (hd : ∀ r a, |d r a| ≤ M)
    (hr : M/(1-b) ≤ rad) (j : ℕ) (hscale : (M/(1-b)+1)*b ≤ mesh j) :
    (∫ ω, meshH (ruleLaw b d p ω) rad j ∂(digitMeasure (fun _ : ℕ => Q))) ≤
      (∑ r, (Q r).toReal*binEntropy b (d r) (p r)) + Real.log 3 := by
  let P := digitMeasure (fun _ : ℕ => Q)
  let f := fun r => binEntropy b (d r) (p r)
  have mf : Measurable (fun ω : ℕ → R => f (ω 0)) := (measurable_of_finite f).comp (measurable_pi_apply 0)
  have ih : Integrable (fun ω : ℕ → R => f (ω 0)) P := Integrable.of_bound mf.aestronglyMeasurable
    (∑ r, ‖f r‖) (Filter.Eventually.of_forall fun ω => single_le_sum (fun r _ => norm_nonneg (f r)) (mem_univ (ω 0)))
  have obs (ω : ℕ → R) : meshH (ruleLaw b d p ω) rad j ≤ f (ω 0)+Real.log 3 := by
    let inst := rule_prob b d p ω
    rw [meshH_in_bits _ _ (rule_bounded hb hlt hM hr d p hd ω)]
    exact observed_first_block hb hlt hM _ _ (fun l => hd (ω l)) j hscale
  have ev := Measure.infinitePi_map_eval (fun _ : ℕ => Q.toMeasure) 0
  change P.map (fun w => w 0) = _ at ev
  calc
    _ ≤ ∫ ω, f (ω 0)+Real.log 3 ∂P := integral_mono (mesh_integrable ..) (ih.add (integrable_const _)) obs
    _ = (∫ r, f r ∂Q.toMeasure) + Real.log 3 := by
      rw [integral_add ih (integrable_const _),← ev,integral_map (measurable_pi_apply _).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable]; simp
    _ = _ := by rw [Q.integral_eq_sum]; rfl

/-- The first N-block bin entropy under its true Bernoulli weights is large
whenever the original infinite scalar laws have large mean entropy at scale j. -/
theorem block_entropy_from_observation (N : ℕ) [NeZero N] (Q : PMF R) {b M rad : ℝ}
    (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (hd : ∀ r a, |d r a| ≤ M)
    (j : ℕ) (hscale : (rad+1)*b^N ≤ mesh j) :
    (∫ ω, meshH (ruleLaw b d p ω) rad j ∂(digitMeasure (fun _ : ℕ => Q))) ≤
      (∑ v : RuleBlock N R, (groupQ N Q v).toReal*binEntropy (b^N) (groupD N b d v) (groupP N p v))+Real.log 3 := by
  let β := b^N
  have hb' : β < 1 := pow_lt_one₀ hb.le hlt (NeZero.ne N)
  have pos := sub_pos.mpr hb'
  have hrad := (div_nonneg hM (sub_pos.mpr hlt).le).trans hr
  have eqR : rad*(1-β)/(1-β) = rad := mul_div_cancel_right₀ _ pos.ne'
  have hd' (v : RuleBlock N R) (z : Letters A v) : |groupD N b d v z| ≤ rad*(1-β) :=
    finite_block_bound N hb _ (fun i => (hd (v i) (z i)).trans ((div_le_iff₀ (sub_pos.mpr hlt)).mp hr))
  rw [regroup_integral N Q hb hlt d p hd (fun ν => meshH ν rad j) (measurable_meshH ..)]
  apply observed_mean (groupQ N Q) (pow_pos hb _) hb' (mul_nonneg hrad pos.le) _ _ hd'
  · exact eqR.le
  · rwa [eqR]

end
end BanajiYu.Components

#print axioms BanajiYu.Components.grouped_rule_law
#print axioms BanajiYu.Components.grouped_rule_scalar
#print axioms BanajiYu.Components.block_entropy_from_observation
