import CommonCadence
import CadenceGenerators
import CadenceDisintegration

/-! One cadence disintegrates the actual stationary probability into
components on which every positive power is ergodic. -/
namespace BanajiYu.Signed.Cadence
open Set Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal Topology MeasureTheory
noncomputable section
abbrev Parameter := Finset ℕ → ℝ
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  (P : Measure X) [IsProbabilityMeasure P]

def parameter (T : X → X) (x : X) : Parameter := fun j => P[test j | invariants T] x

omit [Nonempty X] [IsProbabilityMeasure P] in
theorem parameter_invariant (T : X → X) : Measurable[invariants T] (parameter P T) :=
  @Measurable.of_eval X (Finset ℕ) (fun _ => ℝ) (invariants T) _ (parameter P T)
    (fun j => (stronglyMeasurable_condExp (μ := P) (m := invariants T) (f := test j)).measurable)

omit [Nonempty X] [IsProbabilityMeasure P] in
theorem measurable_parameter (T : X → X) : Measurable (parameter P T) :=
  (parameter_invariant P T).mono (invariants_le T) le_rfl

theorem component_powers (F : Flow P) : ∃ t ∈ Ioc (1:ℝ) 2,
    ∀ᵐ y ∂P.map (parameter P (F.act t)),∀ m : ℕ,m ≠ 0 →
      Ergodic ((F.act t)^[m]) (fiberLaw P (parameter P (F.act t)) y) := by
  obtain ⟨t,ht,av⟩ := common_cadence F (test (X := X)) test_measurable test_bound
  let T := F.act t
  let ψ := parameter P T
  have hψ : Measurable ψ := measurable_parameter P T
  have fixed : ψ ∘ T=ψ := comp_eq_of_measurable_invariants (parameter_invariant P T)
  have mp := F.pres t (zero_lt_one.trans ht.1).le
  have all (j : Finset ℕ) (m : ℕ) : ∀ᵐ x ∂P,m ≠ 0 →
      Tendsto (fun n : ℕ => birkhoffAverage ℝ (T^[m]) (test j) n x) atTop (𝓝 (ψ x j)) := by
    by_cases ne : m=0
    · exact Eventually.of_forall fun _ hn => (hn ne).elim
    · exact (av j m ne).mono fun _ h _ => h
  have common := fiber_ae hψ (ae_all_iff.mpr fun j => ae_all_iff.mpr (all j))
  refine ⟨t,ht,?_⟩
  filter_upwards [common,on_fiber hψ,fiber_preserving mp hψ fixed] with y gen fiber pres
  intro m hm
  apply ergodic_of_test_averages (pres.iterate m) y
  intro j
  filter_upwards [gen,fiber] with x hx hy
  exact hy ▸ hx j m hm

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.component_powers
