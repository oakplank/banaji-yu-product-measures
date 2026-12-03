import RealComponents
import RealSlopeObservation
import RealSupercritical

/-! Under the original strict dimension sum, the actual stationary product
has a disintegration for which almost every component reaches the full
scalar entropy rate, for any product of interval-bounded coefficient laws. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Stationary Cadence
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
variable {k : ℕ} {μ : Fin (k+1) → Measure ℝ}

theorem original_component_rate (A : ∀ i,Presentation (μ i))
    (positive : ∀ i,0 < lowerCorrelationDimension (μ i)) (super : 1 < ∑ i,lowerCorrelationDimension (μ i)) :
    ∀ᶠ n : ℕ in atTop,
      let C := coordinates A n
      let P := stationaryPaths C (weights A n)
      ∃ (τ : ℝ) (hτ : 0 < τ) (ψ : Paths C → Parameter) (Q : Kernel Parameter (Paths C)),
        τ ∈ Ioc (1:ℝ) 2 ∧ Measurable ψ ∧ IsMarkovKernel Q ∧
        P.map (fun x => (ψ x,x))=(P.map ψ) ⊗ₘ Q ∧ Q ∘ₘ P.map ψ=P ∧
        ∀ᵐ y ∂P.map ψ, (∀ m : ℕ,m ≠ 0 → Ergodic ((step C τ hτ.le)^[m]) (Q y)) ∧
          ∀ (ν : Fin (k+1) → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (s : ℝ),0 < s →
            ∀ K : ℝ≥0,(∀ i z a,0 < a → ν i (Metric.ball z a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) →
              ∀ᵐ e ∂Measure.pi ν,∃ R₀ > (0:ℝ),∀ rad ≥ R₀,Tendsto
                (fun j : ℕ => (observation (Q y) (projectedLaw C τ hτ e) rad j/j)/Real.log 2) atTop (𝓝 1) := by
  filter_upwards [original_supercritical_rate A positive super] with n high
  let C := coordinates A n
  let p := weights A n
  change 1 < originalRate C p at high
  obtain ⟨τ,hτ,ψ,Q,ht,mψ,_,mark,mix,joint,good⟩ := original_path_components C p
  refine ⟨τ,hτ,ψ,Q,ht,mψ,mark,joint,mix,?_⟩
  filter_upwards [good] with y hy
  refine ⟨hy.1,?_⟩
  intro ν _ s hs K mass
  have rate := original_slope_observation C τ hτ p (Q y) hy.1 (hy.2.mono fun _ h => h.2) ν hs K mass
  rwa [min_eq_left high.le] at rate

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_component_rate

