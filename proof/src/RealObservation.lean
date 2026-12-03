import RealVectorGap
import StationaryPhysicalRate
import SingletonEntropy

/-! The entropy rate theorem now uses the original word maps, signs, and
unequal real contraction lengths. Its only dynamical hypothesis concerns
the law of the sampled paths. -/
namespace BanajiYu.Signed.RealClock
open Finset Filter MeasureTheory ProbabilityTheory Prefix Stationary
open scoped Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ)

def coordinateOf (S : Similarities) (n : ℕ) : Coordinate n where
  size := S.count
  sys := systemOf S
  q := ⌈2*radius S+4⌉₊
  margin := by
    change radius S - -radius S + 2 ≤ _
    linarith [Nat.le_ceil (2*radius S+4)]

abbrev projectedLaw (e : Fin (k+1) → ℝ) := law (step C τ hτ.le) (projected (shape C τ) (vectorDigit C τ) e)
  (fun P => shapeLaw C τ (shape C τ P)) (Real.exp (-τ))

theorem original_real_observation (P : Measure (Paths C)) [IsProbabilityMeasure P]
    (erg : ∀ N : ℕ,N ≠ 0 → Ergodic ((step C τ hτ.le)^[N]) P)
    (μ : Fin (k+1) → Measure ℝ) (hm : ∀ i,SelfSimilarLaw (μ i)) (hpos : ∀ i,(μ i).support ⊆ Set.Ioi 0)
    (hκ : ∀ i,0 < lowerCorrelationDimension (μ i)) :
    ∀ᵐ x ∂Measure.pi μ,∃ R₀ > (0:ℝ),∀ rad ≥ R₀,
      Tendsto (fun j : ℕ => (observation P (projectedLaw C τ hτ (fun i => (x i)⁻¹)) rad j/j)/Real.log 2)
        atTop (𝓝 (min 1 ((∫ w,nats (shapeLaw C τ (shape C τ w)) ∂P)/τ))) := by
  apply physical_observation_rate (step C τ hτ.le) erg (shape C τ) (measurable_shape C τ) (shapeLaw C τ)
    (vectorDigit C τ) (measurable_vectorDigit C τ) hτ hτ (digitBound_nonneg C τ)
    (fun w z i => vectorDigit_bound C τ w _ z i) μ hm hpos hκ
  exact Eventually.of_forall fun w => Eventually.of_forall fun m u v ne => original_real_vector_gap C τ hτ.le w u v ne

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.coordinateOf
#print axioms BanajiYu.Signed.RealClock.original_real_observation
