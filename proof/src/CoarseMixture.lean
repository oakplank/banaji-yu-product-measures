import TailConvolution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The actual coarse-cell probabilities and the conditional convolution laws.
On an empty cell the choice of a conditional probability has zero weight.
Its value here is the left endpoint of that cell. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory
noncomputable section

def coarseWeights (π : Measure ℝ) [IsProbabilityMeasure π] (R : ℝ)
    (hR : ∀ᵐ x ∂π, |x| ≤ R) (j : ℕ) : PMF (cells R j) :=
  PMF.ofFintype (fun i => π (cellSet j i.val)) (by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top π _)]
    have h := rows_total π R hR j 0
    simpa only [row_mass π R hR j 0,Measure.real] using h)

def cellProbability (π : Measure ℝ) [IsFiniteMeasure π] (j : ℕ) (k : ℤ) : ProbabilityMeasure ℝ := by
  classical
  by_cases hz : π (cellSet j k) = 0
  · exact ⟨Measure.dirac ((k:ℝ)*mesh j),inferInstance⟩
  · exact ⟨conditional π j k,ProbabilityTheory.cond_isProbabilityMeasure hz⟩

lemma cellProbability_pos (π : Measure ℝ) [IsFiniteMeasure π] (j : ℕ) (k : ℤ)
    (hw : π (cellSet j k) ≠ 0) : (cellProbability π j k : Measure ℝ) = conditional π j k := by
  classical
  simp [cellProbability,hw]
  rfl

theorem cell_probability_support (π : Measure ℝ) [IsFiniteMeasure π] (j : ℕ) (k : ℤ) :
    ∀ᵐ x ∂(cellProbability π j k : Measure ℝ),
      (k:ℝ)*mesh j ≤ x ∧ x ≤ (k:ℝ)*mesh j+mesh j := by
  classical
  have hm : 0 ≤ mesh j := by unfold mesh; positivity
  by_cases hz : π (cellSet j k) = 0
  · simp [cellProbability,hz,hm]
  · rw [cellProbability_pos π j k hz]
    have h : ∀ᵐ x ∂(conditional π j k), x ∈ cellSet j k :=
      ProbabilityTheory.ae_cond_mem (cell_meas j k)
    apply h.mono
    intro x hx
    rw [cell_interval] at hx
    simpa only [mesh,div_eq_mul_inv,add_mul,one_mul] using And.intro hx.1 hx.2.le

def rowInput (π : Measure ℝ) [IsFiniteMeasure π] (s : ℝ) (j : ℕ) (k : ℤ) : Measure ℝ :=
  inTailUnits (cellProbability π j k : Measure ℝ) s (k*mesh j)

theorem row_input_prob (π : Measure ℝ) [IsFiniteMeasure π] (s : ℝ) (j : ℕ) (k : ℤ) :
    IsProbabilityMeasure (rowInput π s j k) := by
  unfold rowInput inTailUnits
  apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  exact ((measurable_id.sub measurable_const).div_const s).aemeasurable

theorem row_input_support (π : Measure ℝ) [IsFiniteMeasure π] {s A : ℝ} (hs : 0 < s)
    (j : ℕ) (k : ℤ) (hA : mesh j ≤ A*s) :
    ∀ᵐ x ∂(rowInput π s j k), x ∈ Set.Icc 0 A := by
  apply (ae_map_iff ((measurable_id.sub measurable_const).div_const s).aemeasurable measurableSet_Icc).mpr
  apply (cell_probability_support π j k).mono
  intro x hx
  change 0 ≤ (x-k*mesh j)/s ∧ (x-k*mesh j)/s ≤ A
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hs.le,(div_le_iff₀ hs).mpr (by linarith [hx.2])⟩

theorem conv_bounded (ν θ : Measure ℝ) [SFinite ν] [SFinite θ] {A R : ℝ}
    (hν : ∀ᵐ x ∂ν, |x| ≤ A) (hθ : ∀ᵐ x ∂θ, |x| ≤ R) : ∀ᵐ z ∂(ν ∗ θ), |z| ≤ A+R := by
  apply (ae_map_iff measurable_add.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (continuous_abs.measurable.comp measurable_add) measurable_const)).mpr
  exact hν.mono fun x hx => hθ.mono fun y hy => (abs_add_le x y).trans (add_le_add hx hy)

theorem row_conv_support (π θ : Measure ℝ) [IsFiniteMeasure π] [IsProbabilityMeasure θ] {s A R : ℝ}
    (hs : 0 < s) (j : ℕ) (k : ℤ) (hA : mesh j ≤ A*s) (hθ : ∀ᵐ x ∂θ, |x| ≤ R) :
    ∀ᵐ z ∂((rowInput π s j k) ∗ θ), |z| ≤ A+R := by
  let inst := row_input_prob π s j k
  exact conv_bounded _ _ ((row_input_support π hs j k hA).mono fun x hx => by
    simpa only [abs_of_nonneg hx.1] using hx.2) hθ

/-- The stopped law is a mixture of genuine probabilities on every coarse row.
Empty rows have weight zero. No change is made to the full law or its weights. -/
theorem weighted_row_convolution (π θ : Measure ℝ) [IsProbabilityMeasure π] [IsProbabilityMeasure θ]
    {s : ℝ} (hs : 0 < s) (R : ℝ) (hR : ∀ᵐ x ∂π, |x| ≤ R) (j : ℕ) :
    physicalSum π θ s = ∑ i : cells R j, coarseWeights π R hR j i •
      toPhysical ((rowInput π s j i.val) ∗ θ) s (i.val*mesh j) := by
  classical
  rw [physical_mixture π θ hs.ne' R hR j]
  apply sum_congr rfl
  intro i _
  change π (cellSet j i.val) • _ = π (cellSet j i.val) • _
  by_cases hz : π (cellSet j i.val) = 0
  · rw [hz,zero_smul,zero_smul]
  · rw [rowInput,cellProbability_pos π j i.val hz]

/-- A constant independent of the row, the coarse level, and the fine width
bounds the physical coarse entropy once the stop scale is comparable. -/
theorem row_coarse_entropy (π θ : Measure ℝ) [IsFiniteMeasure π] [IsProbabilityMeasure θ]
    {s A R : ℝ} (hs : 0 < s) (j : ℕ) (k : ℤ) (hstop : s ≤ mesh j) (hA : mesh j ≤ A*s)
    (hθ : ∀ᵐ x ∂θ, |x| ≤ R) :
    dyadicBits (toPhysical ((rowInput π s j k) ∗ θ) s (k*mesh j)) j * Real.log 2 ≤
      Real.log (2*(⌈A+R⌉₊:ℝ)+1)+4 := by
  let ξ := rowInput π s j k
  let inst := row_input_prob π s j k
  have bound := row_conv_support π θ hs j k hA hθ
  have step : |s| * mesh 0 ≤ (1:ℕ)*mesh j := by simpa only [abs_of_pos hs,mesh,pow_zero,inv_one,mul_one,Nat.cast_one,one_mul] using hstop
  have physical := affine_mesh_upper (ξ ∗ θ) bound s (k*mesh j) 0 j 1 step
  have coarse := (mesh_envelope (ξ ∗ θ) (A+R) 0).2
  rw [meshH_in_bits _ _ bound] at coarse
  change dyadicBits (toPhysical (ξ ∗ θ) s (k*mesh j)) j * Real.log 2 ≤ _ at physical
  norm_num only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,mul_one] at coarse physical
  linarith

end
end BanajiYu.Components

#print axioms BanajiYu.Components.weighted_row_convolution
#print axioms BanajiYu.Components.row_input_support
#print axioms BanajiYu.Components.row_conv_support
#print axioms BanajiYu.Components.row_coarse_entropy
