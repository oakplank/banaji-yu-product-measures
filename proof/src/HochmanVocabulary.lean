import ExactTail
import FractalGeometry.SelfConformal.Vocabulary

/-! Exact identification of the strict conditional test with the vocabulary of
the independently developed line-convolution theorem on its native pin. -/
namespace BanajiYu.Components
open Finset MeasureTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section

theorem bits_vocabulary (ν : Measure ℝ) (n : ℕ) :
    dyadicBits ν n = FractalGeometry.SelfConformal.dyadicEntropy ν n := by
  have mc : Measurable (Prefix.cell n) := by unfold Prefix.cell; fun_prop
  unfold dyadicBits FractalGeometry.SelfConformal.dyadicEntropy
  congr 1
  apply tsum_congr
  intro k
  have pre : Prefix.cell n ⁻¹' {k} = FractalGeometry.SelfConformal.cell n k := by
    rw [FractalGeometry.SelfConformal.cell,← cell_interval]
    ext x
    change Prefix.cell n x = k ↔ bin (mesh n) x = k
    rw [mbin]
  rw [Measure.map_apply mc (measurableSet_singleton k),pre]
  simp [summand,Real.negMulLog,Measure.real]

theorem conditional_vocabulary (ν : Measure ℝ) (n : ℕ) (x : ℝ) :
    FractalGeometry.SelfConformal.component ν n x = conditional ν n (bin (mesh n) x) := by
  rw [FractalGeometry.SelfConformal.component,FractalGeometry.SelfConformal.cellOf,conditional,
    cell_interval,mbin,FractalGeometry.SelfConformal.cell]
  rfl

theorem level_probability_vocabulary (ν : Measure ℝ) (ε : ℝ) (m n : ℕ) :
    FractalGeometry.SelfConformal.levelProb ν 0 n (fun j x => FractalGeometry.SelfConformal.dyadicEntropy
      (FractalGeometry.SelfConformal.component ν j x) (j+m) / m < 1-ε) =
      (∑ j ∈ range (n+1), lowLevel ν ε m j)/((n:ℝ)+1) := by
  have levels : Icc 0 (0+n) = range (n+1) := by ext i; simp
  simp only [FractalGeometry.SelfConformal.levelProb,levels,← bits_vocabulary,conditional_vocabulary,lowLevel]

end
end BanajiYu.Components

#print axioms BanajiYu.Components.bits_vocabulary
#print axioms BanajiYu.Components.conditional_vocabulary
#print axioms BanajiYu.Components.level_probability_vocabulary
