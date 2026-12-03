import PhysicalWindowSplit
import NormalizeWindow
import SingleScaleBand

/-! For the selected original physical slope, a probability part of the
actual projected thick law controls all higher frequency windows. -/
namespace BanajiYu.Chart
open Set Finset MeasureTheory ProbabilityTheory Signed.Bands Signed.RealClock Signed.Thin
open scoped ENNReal BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ)

theorem original_window_bands (N : ℕ) [NeZero N] (w : Paths C) (j len : ℕ)
    {A : Set (Fin (k+1) → ℝ)} {c M : ℝ} (hM : 0≤M) (half : Real.exp (-c*len)≤1/2)
    (good : PhysicalWindow C τ hτ N w j len A c M) {e : Fin (k+1) → ℝ} (he : e∈A)
    (geo : ∀ i,SwapGeometry (C i).sys n) :
    ∃ (G ξ : Measure ℝ) (a : ℝ),IsProbabilityMeasure G ∧ 1/2≤a ∧ a≤1 ∧
      (allTablesLaw C).map (projectedThick C (windowStart C τ hτ N w j 0) e)=ENNReal.ofReal a • G+ξ ∧
      ξ.real univ≤Real.exp (-c*len) ∧
      (∀ y : ℝ,G {x | |x-y|≤(Real.exp (-τ)^N)^len}≤ENNReal.ofReal (2*M)) ∧
      ∀ Y : ℝ,0<Y → 1/2≤Y*(Real.exp (-τ)^N)^len → spectralEnergy G (Metric.ball 0 Y)≤ENNReal.ofReal (energyConstant*Y*(2*M)) := by
  let μ := (allTablesLaw C).map (projectedThick C (windowStart C τ hτ N w j 0) e)
  have prob : IsProbabilityMeasure μ := by
    rw [show μ=projectedLaw C τ hτ e (windowStart C τ hτ N w j 0) from original_thick_law C τ hτ _ geo e,
      ← window_value_law C τ hτ e N w j]
    exact ⟨by rw [Measure.map_apply (measurable_windowValue C τ hτ e N w j) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  obtain ⟨ν,ξ,id,loss,windows⟩ := split_window C τ hτ N w j len good he geo
  obtain ⟨G,a,probG,lo,hi,mix,flat⟩ := normalize_window μ ν ξ id (loss.trans half)
    (fun y => {x : ℝ | |x-y|≤(Real.exp (-τ)^N)^len}) windows
  exact ⟨G,ξ,a,probG,lo,hi,mix,loss,flat,fun Y hY hs => single_scale_band G hY hs (by positivity) flat⟩

end
end BanajiYu.Chart
#print axioms BanajiYu.Chart.original_window_bands

