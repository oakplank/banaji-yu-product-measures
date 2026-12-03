import CadenceComponents
import RealBorel
import RealTypical

/-! The genuine product of stationary signed original paths is a mixture
of probability laws which are totally ergodic at one physical cadence.
The original renewal averages hold on almost every component. -/
namespace BanajiYu.Signed.RealClock
open Set Filter MeasureTheory ProbabilityTheory Cadence
open scoped ENNReal MeasureTheory
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n) (p : Weights C)

theorem original_path_components :
    ∃ (τ : ℝ) (hτ : 0 < τ) (ψ : Paths C → Parameter) (Q : Kernel Parameter (Paths C)),
      τ ∈ Ioc (1:ℝ) 2 ∧ Measurable ψ ∧ ψ ∘ step C τ hτ.le=ψ ∧ IsMarkovKernel Q ∧
      Q ∘ₘ (stationaryPaths C p).map ψ=stationaryPaths C p ∧
      (stationaryPaths C p).map (fun x => (ψ x,x))=((stationaryPaths C p).map ψ) ⊗ₘ Q ∧
      ∀ᵐ y ∂(stationaryPaths C p).map ψ,
        (∀ m : ℕ,m ≠ 0 → Ergodic ((step C τ hτ.le)^[m]) (Q y)) ∧
        ∀ᵐ w ∂Q y,ψ w=y ∧ Typical C p w := by
  let P := stationaryPaths C p
  obtain ⟨x,_⟩ := (Eventually.of_forall fun _ : Paths C => True.intro : ∀ᵐ _ ∂P,True).exists
  let nx : Nonempty (Paths C) := ⟨x⟩
  obtain ⟨τ,ht,powers⟩ := component_powers P (physicalFlow C p)
  have hτ := zero_lt_one.trans ht.1
  let T := step C τ hτ.le
  let ψ := parameter P T
  let Q := fiberLaw P ψ
  have mψ : Measurable ψ := measurable_parameter P T
  have step_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (eqn : a=b) : step C a ha=step C b hb := by
    subst b
    rfl
  have act : (physicalFlow C p).act τ=T := step_eq (le_max_right τ 0) hτ.le (max_eq_left hτ.le)
  rw [act] at powers
  refine ⟨τ,hτ,ψ,Q,ht,mψ,MeasurableSpace.comp_eq_of_measurable_invariants (parameter_invariant P T),
    inferInstance,fiber_mixture mψ,(compProd_map_condDistrib mψ.aemeasurable aemeasurable_id).symm,?_⟩
  filter_upwards [powers,on_fiber mψ,fiber_ae mψ (original_stationary_typical C p)] with y hy fiber typ
  exact ⟨hy,fiber.and typ⟩

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_path_components
