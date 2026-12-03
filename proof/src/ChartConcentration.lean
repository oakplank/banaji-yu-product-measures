import ChartInformation
import Mathlib.Probability.Moments.SubGaussian

/-! Exponentially little of a long physical block has information far below
the sum of its true means. The independent laws may differ at each step. -/
namespace BanajiYu.Chart
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {D : ℕ → Type*} [∀ j,Fintype (D j)] [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)]

def expected (p : (j : ℕ) → PMF (D j)) (f : (j : ℕ) → D j → ℝ) (j : ℕ) := ∫ a,f j a ∂(p j).toMeasure

theorem low_information (p : (j : ℕ) → PMF (D j)) (f : (j : ℕ) → D j → ℝ)
    {B δ : ℝ} (hB : 0 < B) (hd : 0 < δ) (bd : ∀ j z,|f j z| ≤ B) (k : ℕ) :
    (digitMeasure p).real {w | δ*k ≤ ∑ j ∈ range k,(expected p f j-f j (w j))} ≤
      Real.exp (-(δ^2/(2*B^2))*(k:ℝ)) := by
  let P := digitMeasure p
  let X := fun j (w : (i : ℕ) → D i) => -f j (w j)
  let Y := fun j (w : (i : ℕ) → D i) => expected p f j-f j (w j)
  let c : ℝ≥0 := (‖B-(-B)‖₊/2)^2
  have val : (c:ℝ)=B^2 := by
    change ((‖B-(-B)‖₊/2:ℝ≥0):ℝ)^2=B^2
    push_cast
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ B- -B)]
    ring
  have int (j) : ∫ w, X j w ∂P = -expected p f j := by
    have ev := Measure.infinitePi_map_eval (fun i => (p i).toMeasure) j
    change P.map (fun w => w j) = _ at ev
    change (∫ w, -f j (w j) ∂P) = _
    rw [integral_neg,expected,← ev,integral_map (measurable_pi_apply _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  have subG (j) : HasSubgaussianMGF (Y j) c P := by
    have m : Measurable (X j) := (measurable_of_finite (fun z => -f j z)).comp (measurable_pi_apply j)
    have br : ∀ᵐ w ∂P,X j w ∈ Icc (-B) B := Eventually.of_forall fun w => by
      have h := abs_le.mp (bd j (w j))
      exact ⟨by dsimp [X]; linarith [h.2],by dsimp [X]; linarith [h.1]⟩
    have h := hasSubgaussianMGF_of_mem_Icc m.aemeasurable br
    rw [int] at h
    convert h using 1
    funext w
    dsimp [Y,X]
    ring
  have ind : iIndepFun Y P := iIndepFun_infinitePi (P := fun j => (p j).toMeasure)
    (X := fun j z => expected p f j-f j z) (fun _ => measurable_of_finite _)
  have he := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun ind (c := c) (n := k)
    (fun j _ => subG j) (mul_nonneg hd.le (Nat.cast_nonneg k))
  apply he.trans_eq
  congr 1
  rw [val]
  by_cases hk : (k:ℝ)=0
  · simp [hk]
  · field_simp

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.low_information
