import TailEntropyGrowth

/-! Restate the derived probability bound at the genuine deterministic stopping
depth. The exceptional event is chosen measurable before shifting the rules. -/
namespace BanajiYu.Components
open MeasureTheory ProbabilityTheory Prefix TailMass Filter Set
open scoped ENNReal BigOperators MeasureTheory Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

def ruleShift (l : ℕ) (ω : ℕ → R) := fun j : ℕ => ω (j+l)

/-- The infinite shifted tail has the original Bernoulli rule law for every
fixed depth, including deterministic depths selected separately at each scale. -/
theorem rule_shift_preserving (Q : PMF R) (l : ℕ) :
    MeasurePreserving (ruleShift (R := R) l) (digitMeasure (fun _ : ℕ => Q)) (digitMeasure (fun _ : ℕ => Q)) := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  let f := fun (ω : ℕ → R) (i : Fin l) => ω i.val
  let T := ruleShift (R := R) l
  have mf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply i.val
  have mt : Measurable T := Measurable.of_eval fun j => measurable_pi_apply (j+l)
  have pair := cut_joint (D := fun _ : ℕ => R) (fun _ => Q) l
  let W := wordLaw (fun _ : Fin l => Q)
  change μ.map (fun ω => (f ω,T ω)) = W.toMeasure.prod μ at pair
  have h := congrArg (Measure.map (Prod.snd : ((Fin l → R) × (ℕ → R)) → (ℕ → R))) pair
  rw [Measure.map_map measurable_snd (mf.prodMk mt),Measure.map_snd_prod,measure_univ,one_smul] at h
  exact ⟨mt,h⟩

def gainsAt (θ : Measure ℝ) (m : ℕ) (ε γ : ℝ) : Prop := ∀ ξ : Measure ℝ, IsProbabilityMeasure ξ →
    (∃ a : ℝ, ξ (Icc a (a+ε⁻¹))ᶜ = 0) → ε < dyadicBits ξ m/m →
    dyadicBits θ m/m + γ ≤ dyadicBits (ξ ∗ θ) m/m

theorem stopped_tail_gain_sets (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad ε : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (hε : 0 < ε) (hε1 : ε < 1) (hdiam : 2*rad ≤ ε⁻¹)
    (hsub : rate Q b d p rad < (1-ε)*Real.log 2) (ρ : ℝ) (hρ : 0 < ρ) :
    let μ := digitMeasure (fun _ : ℕ => Q)
    ∃ γ > 0, ∀ᶠ m : ℕ in atTop, ∃ E : Set (ℕ → R), MeasurableSet E ∧
      ∀ l : ℕ, μ.real ((ruleShift l) ⁻¹' E) < ρ ∧ ∀ ω ∉ (ruleShift l) ⁻¹' E,
        gainsAt (ruleLaw b d p (ruleShift l ω)) m ε γ := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  obtain ⟨γ,hγ,h⟩ := random_tail_gain Q d p hb hlt hM hr hd hε hε1 hdiam hsub ρ hρ
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h] with m hm
  let B := {ω | ¬ gainsAt (ruleLaw b d p ω) m ε γ}
  let E := toMeasurable μ B
  have mE : MeasurableSet E := measurableSet_toMeasurable ..
  refine ⟨E,mE,?_⟩
  intro l
  have mp := rule_shift_preserving Q l
  constructor
  · have eq : μ ((ruleShift l) ⁻¹' E) = μ E := mp.measure_preimage mE.nullMeasurableSet
    change (μ ((ruleShift l) ⁻¹' E)).toReal < ρ
    rw [eq,show μ E = μ B from measure_toMeasurable B]
    exact hm
  · intro ω hw
    by_contra hn
    exact hw (subset_toMeasurable μ B hn)

end
end BanajiYu.Components

#print axioms BanajiYu.Components.rule_shift_preserving
#print axioms BanajiYu.Components.stopped_tail_gain_sets
