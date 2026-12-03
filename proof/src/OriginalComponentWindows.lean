import OriginalComponentRate
import PhysicalSlopeWindows

/-! Under the original strict dimension sum, first fix a component and
a typical path. The coefficient laws may then depend on this entire path. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Stationary Cadence Chart
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
variable {k : ℕ} {μ : Fin (k+1) → Measure ℝ}

theorem original_component_windows (A : ∀ i,Presentation (μ i))
    (positive : ∀ i,0 < lowerCorrelationDimension (μ i)) (super : 1 < ∑ i,lowerCorrelationDimension (μ i)) :
    ∀ᶠ n : ℕ in atTop,
      let C := coordinates A n
      let P := stationaryPaths C (weights A n)
      ∃ (τ : ℝ) (hτ : 0 < τ) (ψ : Paths C → Parameter) (Q : Kernel Parameter (Paths C)),
        τ ∈ Ioc (1:ℝ) 2 ∧ Measurable ψ ∧ IsMarkovKernel Q ∧
        P.map (fun x => (ψ x,x))=(P.map ψ) ⊗ₘ Q ∧ Q ∘ₘ P.map ψ=P ∧
        ∀ᵐ y ∂P.map ψ,∀ᵐ w ∂Q y,∀ (ν : Fin (k+1) → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
          (s : ℝ),0 < s → ∀ K : ℝ≥0,(∀ i z a,0 < a → ν i (Metric.ball z a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) →
          ∀ᵐ e ∂Measure.pi ν,∀ (q : ℝ),0 ≤ q → q < 1 → ∀ cut : ℝ,∃ (N : ℕ) (r c : ℝ),
            N ≠ 0 ∧ cut < τ*N ∧ 0 < r ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop,∀ len : ℕ,j ≤ 3*len →
              PhysicalWindow C τ hτ N w j len (slopeBall e r) c (Real.exp (-(q*(τ*N))*len)) := by
  filter_upwards [original_component_rate A positive super] with n hn
  obtain ⟨τ,hτ,ψ,Q,period,mψ,mark,joint,mixture,component⟩ := hn
  let C := coordinates A n
  refine ⟨τ,hτ,ψ,Q,period,mψ,mark,joint,mixture,?_⟩
  filter_upwards [component] with y hy
  filter_upwards [physical_slope_windows C τ hτ hy.1] with w hw
  intro ν _ s hs K bound
  exact (hy.2 ν s hs K bound).mono fun e rate => hw e rate

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_component_windows

