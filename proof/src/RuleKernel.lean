import EntropyBlocks
import MeshLevels

/-! Realize all conditional scalar laws on one fixed probability space by
drawing independently for each possible rule, then using the selected digit.
This makes the component statistics measurable in the selected rule path. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ r,Fintype (A r)] [∀ r,MeasurableSpace (A r)] [∀ r,MeasurableSingletonClass (A r)]

abbrev Seed (A : R → Type*) := (r : R) → A r
abbrev seeds (p : (r : R) → PMF (A r)) := digitMeasure (fun _ : ℕ => wordLaw p)

omit [MeasurableSpace R] [MeasurableSingletonClass R] in
private lemma marginal (p : (r : R) → PMF (A r)) (r : R) :
    (wordLaw p).toMeasure.map (fun z => z r) = (p r).toMeasure := by
  have iden : (wordLaw p).toMeasure = Measure.infinitePi (fun r => (p r).toMeasure) := by
    apply Measure.ext_of_singleton
    intro a
    simp only [Measure.infinitePi_eq_pi,Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),wordLaw_apply]
  rw [iden,Measure.infinitePi_map_eval]

omit [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem seed_law (p : (r : R) → PMF (A r)) (ω : ℕ → R) :
    (seeds p).map (fun (s : ℕ → Seed A) (j : ℕ) => s j (ω j)) =
      digitMeasure (fun j => p (ω j)) := by
  unfold seeds digitMeasure
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => (wordLaw p).toMeasure) (fun j => measurable_pi_apply (ω j))]
  simp_rw [marginal]

def ruleLaw (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (ω : ℕ → R) :=
  fullScalarLaw b (fun j => d (ω j)) (fun j => p (ω j))

theorem measurable_rule_mass (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    {E : Set ℝ} (hE : MeasurableSet E) : Measurable (fun ω => (ruleLaw b d p ω) E) := by
  let f := fun z : (ℕ → R) × (ℕ → Seed A) => ∑' j : ℕ, b^j*d (z.1 j) (z.2 j (z.1 j))
  let draw := fun z : R × Seed A => d z.1 (z.2 z.1)
  have md (j : ℕ) : Measurable (fun z : (ℕ → R) × (ℕ → Seed A) => d (z.1 j) (z.2 j (z.1 j))) := by
    let pair := fun z : (ℕ → R) × (ℕ → Seed A) => (z.1 j,z.2 j)
    have m : Measurable pair := ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_of_finite draw).comp m
  have mf : Measurable f := Measurable.tsum fun j => measurable_const.mul (md j)
  have me : Measurable (fun ω => seeds p (Prod.mk ω ⁻¹' (f ⁻¹' E))) :=
    measurable_measure_prodMk_left (mf hE)
  suffices h : (fun ω => seeds p (Prod.mk ω ⁻¹' (f ⁻¹' E))) = (fun ω => (ruleLaw b d p ω) E) by
    rw [← h]
    exact me
  funext ω
  let T := fun (s : ℕ → Seed A) (j : ℕ) => s j (ω j)
  have mt : Measurable T := Measurable.of_eval (fun j => (measurable_pi_apply _).comp (measurable_pi_apply j))
  have mc : Measurable (fun w : (i : ℕ) → A (ω i) => ∑' j : ℕ, b^j*d (ω j) (w j)) :=
    Measurable.tsum fun j => measurable_const.mul ((measurable_of_finite (d (ω j))).comp (measurable_pi_apply j))
  rw [ruleLaw,fullScalarLaw,← seed_law p ω,Measure.map_map mc mt,Measure.map_apply (mc.comp mt) hE]
  rfl

theorem measurable_table (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    (H h : ℝ) (I J : Finset ℤ) (i : I) (v : J) :
    Measurable fun ω => table (ruleLaw b d p ω) H h I J i v :=
  (measurable_rule_mass b d p ((measurableSet_eq_fun ((measurable_id.div_const H).floor) measurable_const).inter
    (measurableSet_eq_fun ((measurable_id.div_const h).floor) measurable_const))).ennreal_toReal

theorem measurable_meshH (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    (rad : ℝ) (j : ℕ) : Measurable fun ω => meshH (ruleLaw b d p ω) rad j := by
  unfold meshH
  exact univ.measurable_fun_sum fun i _ => Real.continuous_negMulLog.measurable.comp
    (measurable_rule_mass b d p (measurableSet_eq_fun ((measurable_id.div_const (mesh j)).floor)
      measurable_const)).ennreal_toReal

end
end BanajiYu.Components

#print axioms BanajiYu.Components.seed_law
#print axioms BanajiYu.Components.measurable_rule_mass
#print axioms BanajiYu.Components.measurable_table
#print axioms BanajiYu.Components.measurable_meshH
