import HochmanVocabulary
import FractalGeometry.Hochman.Main

/-! Apply the proved entropy-growth theorem to the actual random scalar tail.
The exceptional probability is in the genuine law of the Bernoulli rules. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter Set
open scoped ENNReal BigOperators MeasureTheory Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

/-- With high probability one genuine Bernoulli tail gains a common positive
amount of normalized entropy against every admissible positive-entropy law.
Both the increment and the minimum resolution are produced by the proof. -/
theorem random_tail_gain (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad ε : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (hε : 0 < ε) (hε1 : ε < 1) (hdiam : 2*rad ≤ ε⁻¹)
    (hsub : rate Q b d p rad < (1-ε)*Real.log 2) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ γ > 0, ∀ᶠ n : ℕ in atTop,
      (digitMeasure (fun _ : ℕ => Q)).real {ω | ¬ ∀ ξ : Measure ℝ, IsProbabilityMeasure ξ →
        (∃ a : ℝ, ξ (Icc a (a+ε⁻¹))ᶜ = 0) →
        ε < dyadicBits ξ n / n →
        dyadicBits (ruleLaw b d p ω) n / n + γ ≤ dyadicBits (ξ ∗ ruleLaw b d p ω) n / n} < ρ := by
  obtain ⟨η₀,h₀,inv⟩ := FractalGeometry.Hochman.entropyGrowth_of_offset ε hε hε1
  let η := η₀/2
  have hη : 0 < η := half_pos h₀
  obtain ⟨m₀,good⟩ := actual_tail_test Q d p hb hlt hM hr hd hsub η ρ hη hρ
  let m := max 1 m₀
  obtain ⟨γ,hγ,N,gain⟩ := inv m (le_max_left ..) η hη (half_lt_self h₀)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [eventually_ge_atTop N,good m (le_max_right ..)] with n hn hg
  refine (measureReal_mono (s₂ := {ω | (∑ j ∈ range (n+1),
    lowLevel (ruleLaw b d p ω) ε m j)/((n:ℝ)+1) ≤ 1-η}) ?_).trans_lt hg
  intro ω hbad
  by_contra he
  let θ := ruleLaw b d p ω
  have hlow : 1-η < FractalGeometry.SelfConformal.levelProb θ 0 n (fun j x =>
      FractalGeometry.SelfConformal.dyadicEntropy (FractalGeometry.SelfConformal.component θ j x)
        (j+m)/m < 1-ε) := by
    rw [level_probability_vocabulary]
    exact lt_of_not_ge he
  have inst := rule_prob b d p ω
  have hae : ∀ᵐ x ∂θ, x ∈ Icc (-rad) (-rad+ε⁻¹) := (rule_bounded hb hlt hM hr d p hd ω).mono
    (fun x hx => ⟨(abs_le.mp hx).1,(abs_le.mp hx).2.trans (by linarith)⟩)
  have support : θ (Icc (-rad) (-rad+ε⁻¹))ᶜ = 0 := ae_iff.mp hae
  apply hbad
  intro ξ hξ hs hinfo
  rcases hs with ⟨a,ha⟩
  have input := gain n hn 0 ξ θ hξ inst ⟨a,by simpa only [pow_zero,div_one] using ha⟩
    ⟨-rad,by simpa only [pow_zero,div_one] using support⟩
    (by simpa only [zero_add,← bits_vocabulary] using hinfo) hlow
  simpa only [zero_add,← bits_vocabulary] using input

end
end BanajiYu.Components

#print axioms BanajiYu.Components.random_tail_gain

