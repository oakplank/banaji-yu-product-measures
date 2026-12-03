import RealPresentation

/-! The strict sum in the original conjecture gives one common word length
whose actual mean number of retained nats per unit physical time exceeds one. -/
namespace BanajiYu.Signed.RealClock
open Finset Filter MeasureTheory ProbabilityTheory Stationary
open scoped Topology BigOperators
noncomputable section

theorem original_supercritical_rate {k : ℕ} {μ : Fin k → Measure ℝ} (A : ∀ i,Presentation (μ i))
    (positive : ∀ i,0 < lowerCorrelationDimension (μ i)) (super : 1 < ∑ i,lowerCorrelationDimension (μ i)) :
    ∀ᶠ n : ℕ in atTop,1 < presentedRate A n := by
  let H := ∑ i,lowerCorrelationDimension (μ i)
  have hH : 1<H := super
  have hp : 0<H := zero_lt_one.trans hH
  obtain ⟨θ,hθ,hl⟩ := exists_between (inv_lt_one_of_one_lt₀ hH)
  have θp := (inv_pos.mpr hp).trans hθ
  have mass : 1<θ*H := by
    calc
      1 = H⁻¹*H := (inv_mul_cancel₀ hp.ne').symm
      _ < θ*H := mul_lt_mul_of_pos_right hθ hp
  have each (i : Fin k) := original_coordinate_branch A i
    (mul_nonneg θp.le (positive i).le) (mul_lt_of_lt_one_left (positive i) hl)
  filter_upwards [eventually_all.mpr each] with n hn
  change 1 < ∑ i,meanReward (coordinates A n) (weights A n) i/meanRoof (coordinates A n) (weights A n) i
  calc
    1 < θ*H := mass
    _ = ∑ i,θ*lowerCorrelationDimension (μ i) := mul_sum _ _ _
    _ ≤ _ := sum_le_sum fun i _ => (hn i).le

theorem original_supercritical_scalar {k : ℕ} {μ : Fin (k+1) → Measure ℝ} (hm : ∀ i,SelfSimilarLaw (μ i))
    (hpos : ∀ i,(μ i).support ⊆ Set.Ioi 0) (positive : ∀ i,0 < lowerCorrelationDimension (μ i))
    (super : 1 < ∑ i,lowerCorrelationDimension (μ i)) :
    ∃ A : ∀ i,Presentation (μ i),∀ᶠ n : ℕ in atTop,
      1 < presentedRate A n ∧ ∀ τ (hτ : 0<τ) (P : Measure (Paths (coordinates A n))) [IsProbabilityMeasure P],
        (∀ N : ℕ,N ≠ 0 → Ergodic ((step (coordinates A n) τ hτ.le)^[N]) P) →
        (∀ᵐ w ∂P,Typical (coordinates A n) (weights A n) w) →
        ∀ adjust : Fin (k+1) → ℝ,(∀ i,adjust i ≠ 0) → ∀ᵐ x ∂Measure.pi μ,∃ R₀ > (0:ℝ),∀ rad ≥ R₀,
          Tendsto (fun j : ℕ => (observation P
            (projectedLaw (coordinates A n) τ hτ (fun i => adjust i*(x i)⁻¹)) rad j/j)/Real.log 2)
            atTop (𝓝 1) := by
  let A := fun i => Classical.choice (present (hm i))
  refine ⟨A,?_⟩
  filter_upwards [original_supercritical_rate A positive super] with n high
  refine ⟨high,?_⟩
  intro τ hτ P _ erg typ adjust hn
  have obs := calibrated_original_rate (coordinates A n) τ hτ (weights A n) P erg typ adjust hn μ hm hpos positive
  change 1 < originalRate (coordinates A n) (weights A n) at high
  rwa [min_eq_left high.le] at obs

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_supercritical_rate
#print axioms BanajiYu.Signed.RealClock.original_supercritical_scalar
