import OriginalComponentWindows
import OriginalThinPresentation
import OriginalInputSplit
import CommonIntervalPower

/-! The slope now comes from the actual conditional input. Its raw path
is the same one used to define all moving thick-word windows. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Chart Coding Thin Cadence Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0 < τ)

abbrev inputAt (w : Paths C) (i : Fin (k+1)) := conditional (C i).sys (C i).q n (w i).rule
abbrev goodSlope (w : Paths C) (e : Fin (k+1) → ℝ) :=
  ∀ (q : ℝ),0 ≤ q → q < 1 → ∀ cut : ℝ,∃ (N : ℕ) (r c : ℝ),
    N ≠ 0 ∧ cut < τ*N ∧ 0 < r ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop,∀ len : ℕ,j ≤ 3*len →
      PhysicalWindow C τ hτ N w j len (slopeBall e r) c (Real.exp (-(q*(τ*N))*len))

theorem inputAt_bounded (w : Paths C) (i : Fin (k+1)) (G : SwapGeometry (C i).sys n) :
    ∃ M > (0:ℝ),∀ᵐ x ∂inputAt C w i,|x| ≤ M := by
  let S := (C i).sys
  let M := |S.lo|+|S.hi|+1
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  apply (ae_map_iff (measurable_input_at S (C i).q n (w i).rule).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)).mpr
  apply Eventually.of_forall
  intro u
  have h := input_mem S (C i).q n G (w i).rule u
  change |input S (C i).q n (w i).rule u| ≤ M
  dsimp [M]
  exact abs_le.mpr ⟨by linarith [neg_abs_le S.lo,h.1,abs_nonneg S.hi],by linarith [le_abs_self S.hi,h.2,abs_nonneg S.lo]⟩

theorem path_gradient_windows (w : Paths C) (geo : ∀ i,Nonempty (SwapGeometry (C i).sys n))
    (thin : ∀ i,∃ (s : ℝ) (K : ℝ≥0),0 < s ∧ ∀ y a,0 < a →
      binaryLaw (amplitudes (C i).sys (w i).rule) (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s))
    (slope : ∀ (ν : Fin (k+1) → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (s : ℝ),0 < s → ∀ K : ℝ≥0,
      (∀ i z a,0 < a → ν i (ball z a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) → ∀ᵐ e ∂Measure.pi ν,goodSlope C τ hτ w e)
    (t : Fin (k+1) → ℝ) (nz : ∀ i,t i ≠ 0) :
    ∀ᵐ x ∂Measure.pi (inputAt C w),goodSlope C τ hτ w (fun i => t i*(x i)⁻¹) := by
  let G := fun i => Classical.choice (geo i)
  let φ := fun i (x : ℝ) => t i*x⁻¹
  let ν := fun i => (inputAt C w i).map (φ i)
  have mf (i) : Measurable (φ i) := measurable_const.mul measurable_inv
  let probs : ∀ i,IsProbabilityMeasure (ν i) := fun i => ⟨by simp only [ν,Measure.map_apply (mf i) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have per (i) : ∃ (s : ℝ) (K : ℝ≥0),0 < s ∧ ∀ y a,0 < a → ν i (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s) := by
    obtain ⟨s,K,hs,mass⟩ := thin i
    have point := conditional_interval (C i).sys (C i).q n (G i) (w i).rule K mass
    obtain ⟨M,hM,bound⟩ := inputAt_bounded C w i (G i)
    obtain ⟨D,hD⟩ := conditional_reciprocal (inputAt C w i) hM bound hs K point (nz i)
    exact ⟨s,D,hs,hD⟩
  obtain ⟨s,K,hs,mass⟩ := common_interval_power ν per
  have mv : Measurable (fun x : Fin (k+1) → ℝ => fun i => φ i (x i)) :=
    Measurable.of_eval fun i => (mf i).comp (measurable_pi_apply i)
  apply ae_of_ae_map mv.aemeasurable
  rw [Measure.pi_map_pi (fun i => (mf i).aemeasurable)]
  exact slope ν s hs K mass

variable {μ : Fin (k+1) → Measure ℝ}

theorem original_gradient_windows (A : ∀ i,Presentation (μ i))
    (positive : ∀ i,0 < lowerCorrelationDimension (μ i)) (super : 1 < ∑ i,lowerCorrelationDimension (μ i)) :
    ∀ᶠ n : ℕ in atTop,
      let C := coordinates A n
      let P := stationaryPaths C (weights A n)
      ∃ (τ : ℝ) (hτ : 0 < τ) (ψ : Paths C → Parameter) (Q : Kernel Parameter (Paths C)),
        τ ∈ Ioc (1:ℝ) 2 ∧ Measurable ψ ∧ IsMarkovKernel Q ∧
        P.map (fun x => (ψ x,x))=(P.map ψ) ⊗ₘ Q ∧ Q ∘ₘ P.map ψ=P ∧
        ∀ᵐ y ∂P.map ψ,∀ᵐ w ∂Q y,∀ t : Fin (k+1) → ℝ,(∀ i,t i ≠ 0) →
          ∀ᵐ x ∂Measure.pi (inputAt C w),goodSlope C τ hτ w (fun i => t i*(x i)⁻¹) := by
  filter_upwards [original_component_windows A positive super,actual_thin_coordinates A positive] with m windows marks
  obtain ⟨τ,hτ,ψ,Q,ht,mψ,mark,joint,mix,typ⟩ := windows
  let D := coordinates A m
  let P := stationaryPaths D (weights A m)
  refine ⟨τ,hτ,ψ,Q,ht,mψ,mark,joint,mix,?_⟩
  have transfer := Measure.ae_ae_of_ae_comp (κ := Q) (μ := P.map ψ) (mix.symm ▸ marks.2)
  filter_upwards [typ,transfer] with y yw yt
  filter_upwards [yw,yt] with w hw ht
  exact path_gradient_windows D τ hτ w marks.1 ht hw

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.path_gradient_windows
#print axioms BanajiYu.Signed.RealClock.original_gradient_windows
