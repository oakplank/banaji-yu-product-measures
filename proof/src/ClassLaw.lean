import ClassMinorant
import TickTrace

/-! Turn the proved real stationary weights and finite matrix inequalities
into probability measures and domination of every measurable set. -/
namespace BanajiYu.Signed.Markov
open Finset MeasureTheory ProbabilityTheory Relation
open scoped ENNReal BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]

def classPMF (K : S → S → ℝ) (h : S) (ρ : S → ℝ) (hp : ∀ s,0 < ρ s) : PMF (classSet K h) :=
  PMF.ofFintype (fun t => ENNReal.ofReal (classWeight K h ρ t)) (by
    have pos (t : classSet K h) : 0 ≤ classWeight K h ρ t :=
      div_nonneg (hp _).le (sum_nonneg fun i _ => (hp i).le)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i),class_normalized K h ρ hp,ENNReal.ofReal_one])

omit [DecidableEq S] in
theorem class_pmf_weight (K : S → S → ℝ) (h : S) (ρ : S → ℝ) (hp : ∀ s,0<ρ s) (t : classSet K h) :
    classPMF K h ρ hp t = ENNReal.ofReal (classWeight K h ρ t) := rfl

def toClass (K : S → S → ℝ) (h : S) (s : S) : classSet K h := by
  classical
  exact if m : s ∈ classSet K h then ⟨s,m⟩ else ⟨h,by simp [classSet,show Reach K h h from ReflTransGen.refl]⟩

theorem class_identity (K : S → S → ℝ) (h : S) (s : classSet K h) : toClass K h s.val = s := by
  simp [toClass,s.2]

omit [DecidableEq S] in
theorem atom_domination [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ ν : Measure S) (atoms : ∀ s,μ {s} ≤ ν {s}) : μ ≤ ν := by
  classical
  intro E
  let F := univ.filter (fun v => v ∈ E)
  have cover : (↑F : Set S) = E := by ext; simp [F]
  rw [← cover,← sum_measure_singleton,← sum_measure_singleton]
  exact sum_le_sum fun i _ => atoms i

end
end BanajiYu.Signed.Markov

#print axioms BanajiYu.Signed.Markov.class_pmf_weight
#print axioms BanajiYu.Signed.Markov.class_identity
#print axioms BanajiYu.Signed.Markov.atom_domination
