import ChartRestriction
import PhaseBlocks

/-! All neighborhood information values come from a finite set of partial
sums. This includes zero weights and blocks with no completed word. -/
namespace BanajiYu.Chart
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

theorem finite_near_information {R : Type*} [Fintype R] {A : R → Type*} [∀ r,Fintype (A r)]
    (p : (r : R) → PMF (A r)) :
    ∃ B > (0:ℝ),∀ r (b : ℝ) (L : ℕ) (d : A r → ℝ) (a : A r),|nearInfo b L d (p r) a| ≤ B := by
  classical
  let F := fun (r : R) (s : Finset (A r)) => |Real.log (∑ x ∈ s,(p r x).toReal)|
  let B := ∑ r,∑ s : Finset (A r),F r s
  have nonneg (r : R) : 0 ≤ ∑ s : Finset (A r),F r s := sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0 ≤ B := sum_nonneg fun r _ => nonneg r
  refine ⟨B+1,by linarith,?_⟩
  intro r b L d a
  let s := univ.filter fun x => |d x-d a| ≤ (L:ℝ)*b
  have val : |nearInfo b L d (p r) a|=F r s := by simp only [nearInfo,abs_neg,nearMass,F,s,sum_filter]
  rw [val]
  exact ((single_le_sum (f := F r) (fun x _ => abs_nonneg _) (mem_univ s)).trans
    (single_le_sum (fun i _ => nonneg i) (mem_univ r))).trans (by dsimp [B]; linarith)

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.finite_near_information

