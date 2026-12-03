import PhysicalAffineLaw
import OriginalWindowBands
import ThreeBandTransfer

/-! At every good physical prefix the actual calibrated affine input
has a positive probability part with the three-band estimate. -/
namespace BanajiYu.Signed.RealClock
open Set Finset MeasureTheory ProbabilityTheory Prefix Chart Coding Thin Bands Continue45
open scoped BigOperators ENNReal Convolution
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (P : Paths C) (e : Fin (k+1) → ℝ)

theorem one_swap_bounds_noise (t : ℝ) (i : Fin (k+1)) :
    ‖charFun (noiseLaw C P e) t‖≤‖charFun (binaryLaw (amplitudes (C i).sys (P i).rule)) (levelCoeff C P e i*t)‖ := by
  classical
  let f := fun j => ‖charFun (binaryLaw (amplitudes (C j).sys (P j).rule)) (levelCoeff C P e j*t)‖
  rw [noise_modulus]
  change (∏ j,f j)≤f i
  rw [← Finset.mul_prod_erase univ f (mem_univ i)]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => norm_charFun_le_one _))

variable (τ : ℝ) (hτ : 0<τ)
theorem affine_window_bands (N : ℕ) [NeZero N] (j len : ℕ)
    {A : Set (Fin (k+1) → ℝ)} {c M U V T v : ℝ} (hM : 0≤M) (half : Real.exp (-c*len)≤1/2)
    (win : PhysicalWindow C τ hτ N P j len A c M) (he : e∈A) (geo : ∀ i,SwapGeometry (C i).sys n)
    (hU : 0<U) (hV : 0<V) (vt : V≤T) (scale : 1/2≤T*(Real.exp (-τ)^N)^len)
    (hit : ∀ t∈frequencyAnnulus V T,∃ i,
      let Q := windowStart C τ hτ N P j 0
      ‖charFun (binaryLaw (amplitudes (C i).sys (Q i).rule)) (levelCoeff C Q e i*t)‖≤v) :
    let Q := windowStart C τ hτ N P j 0
    let μ := (inputProducts C (pathStreams C Q)).map (linearTail C Q e)
    ∃ (L ξ : Measure ℝ) (a : ℝ),IsProbabilityMeasure L ∧ 1/2≤a ∧ a≤1 ∧
      μ=ENNReal.ofReal a • L+ξ ∧ ξ.real univ≤Real.exp (-c*len) ∧
      L≪μ ∧ (∫⁻ t,ENNReal.ofReal (‖charFun L t‖^2*(boxMultiplier (t/U))^2))≤ENNReal.ofReal (bandCost U V T v (2*M)) := by
  let Q := windowStart C τ hτ N P j 0
  let σ := noiseLaw C Q e
  let D := (allTablesLaw C).map (projectedThick C Q e)
  let μ := (inputProducts C (pathStreams C Q)).map (linearTail C Q e)
  have pr : IsProbabilityMeasure D := ⟨by
    change ((allTablesLaw C).map (projectedThick C Q e)) univ=1
    rw [Measure.map_apply (measurable_projectedThick C Q e) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  obtain ⟨G,η,a,prob,lo,hi,sp,lost,windows,_⟩ := original_window_bands C τ hτ N P j len hM half win he geo
  have pos : 0<a := by linarith
  have rem : IsFiniteMeasure η := isFiniteMeasure_of_le D (by
    change η≤(allTablesLaw C).map (projectedThick C Q e)
    rw [sp]
    exact Measure.le_iff.mpr (fun E _ => by rw [Measure.add_apply]; exact le_add_self))
  let L := σ ∗ G
  let ξ := σ ∗ η
  have split : μ=ENNReal.ofReal a • L+ξ := by
    rw [show μ=σ ∗ D from affine_convolution C Q e geo,show D=ENNReal.ofReal a • G+η from sp,
      Measure.conv_add,Measure.conv_smul_right]
  have loss : ξ.real univ=η.real univ := by
    change (Measure.map (fun z : ℝ × ℝ => z.1+z.2) (σ.prod η)).real univ=_
    rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measureReal_def,show (Set.univ : Set (ℝ × ℝ))=Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
      Measure.prod_prod,measure_univ,one_mul]
    rfl
  have ac : L≪μ := by
    intro B null
    rw [split,Measure.add_apply,Measure.smul_apply,smul_eq_mul,add_eq_zero] at null
    exact (mul_eq_zero.mp null.1).resolve_left (ENNReal.ofReal_pos.mpr pos).ne'
  refine ⟨L,ξ,a,inferInstance,lo,hi,split,loss.le.trans lost,ac,?_⟩
  have norm (t : ℝ) : ‖charFun L t‖=‖charFun σ t‖*‖charFun G t‖ := by change ‖charFun (σ ∗ G) t‖=_; rw [charFun_conv,norm_mul]
  apply three_band_energy L G hU hV vt (by positivity) scale (by positivity) windows
  · intro t; rw [norm]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _)
  · intro t ht
    obtain ⟨i,h⟩ := hit t ht
    rw [norm]
    exact mul_le_mul_of_nonneg_right ((one_swap_bounds_noise C Q e t i).trans h) (norm_nonneg _)

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.one_swap_bounds_noise
#print axioms BanajiYu.Signed.RealClock.affine_window_bands
