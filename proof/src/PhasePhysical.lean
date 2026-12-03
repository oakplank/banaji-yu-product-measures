import PhaseProjection

/-! The independent coefficient vector is the reciprocal of an actual
original self-similar input. The joint clock phase has an arbitrary law. -/
namespace BanajiYu.Stationary
open Finset Filter Set MeasureTheory ProbabilityTheory Prefix Components Signed
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

theorem physical_phase_gap {Ω R : Type*} [MeasurableSpace Ω] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ v,Fintype (A v)] [∀ v,Nonempty (A v)] {k : ℕ}
    (T : Ω → Ω) (r : Ω → R) (d : Ω → (v : R) → A v → Fin (k+1) → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (mt : Measurable T) (mr : Measurable r)
    (md : ∀ v z i,Measurable fun w => d w v z i) {τ S : ℝ} (hS : 0<S)
    (μ : Fin (k+1) → Measure ℝ) (hm : ∀ i,SelfSimilarLaw (μ i)) (hpos : ∀ i,(μ i).support ⊆ Ioi 0)
    (hκ : ∀ i,0 < lowerCorrelationDimension (μ i))
    (gap : ∀ᵐ w ∂P,∀ᶠ m : ℕ in atTop,∀ u v : physicalWord (A := A) T r w m,u ≠ v → ∃ i,
      Real.exp (-S*m) ≤ |coordinatePrefix T r d (Real.exp (-τ)) w m u i-coordinatePrefix T r d (Real.exp (-τ)) w m v i|) :
    ∃ D > (0:ℝ),∀ᵐ x ∂Measure.pi μ,∀ᵐ w ∂P,ExponentialGap τ D (fun j => projected r d (fun i => (x i)⁻¹) (T^[j] w)) := by
  classical
  let a := univ.inf' (Finset.univ_nonempty : (univ : Finset (Fin (k+1))).Nonempty)
    (fun i => lowerCorrelationDimension (μ i))
  have ha : 0 < a := (lt_inf'_iff _).mpr (fun i _ => hκ i)
  let s := a/4
  have hs : 0 < s := by dsimp [s]; positivity
  have less (i) : 2*s < lowerCorrelationDimension (μ i) := by
    have hi : a ≤ lowerCorrelationDimension (μ i) := inf'_le _ (mem_univ i)
    dsimp [s]
    linarith
  choose K bound using fun i => reciprocal_power (μ i) (hm i) (hpos i) hs (less i)
  let ν := fun i => (μ i).map (fun x : ℝ => x⁻¹)
  let inst (i) : IsProbabilityMeasure (μ i) := (hm i).1
  let inst' (i) : IsProbabilityMeasure (ν i) := (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have allBound (i y r) (hr : 0 < r) :
      ν i (Metric.ball y r) ≤ ENNReal.ofReal (((∑ j,K j : ℝ≥0):ℝ)*r^s) := by
    apply (bound i y r hr).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
    exact_mod_cast single_le_sum (f := K) (fun _ _ => bot_le) (mem_univ i)
  obtain ⟨D,hD,he⟩ := phase_gap T r d P mt mr md hS hs ν (∑ j,K j) allBound gap
  have measureMap := measurePreserving_pi μ ν (f := fun _ (x:ℝ) => x⁻¹)
    (fun i => (⟨measurable_inv,rfl⟩ : MeasurePreserving _ (μ i) (ν i)))
  exact ⟨D,hD,measureMap.quasiMeasurePreserving.ae he⟩

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.physical_phase_gap
