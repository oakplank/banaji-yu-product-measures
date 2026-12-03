import TickCoding
import SingletonEntropy
import DigitPushforward

/-! The physical unit alphabet and the original stride alphabet have
identical conditional probability measures under their explicit bijection. -/
namespace BanajiYu.Signed.Tick.Letters
open Finset MeasureTheory ProbabilityTheory Prefix Mask
open scoped ENNReal BigOperators
noncomputable section

theorem uniform_equiv {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (E : A ≃ B) :
    (PMF.uniformOfFintype A).map E = PMF.uniformOfFintype B := by
  classical
  ext y
  have single (x : A) (_ : x ∈ univ) (ne : x ≠ E.symm y) : (if y = E x then (PMF.uniformOfFintype A) x else 0) = 0 := by
    apply ite_eq_right
    exact fun h => ne ((E.symm_apply_eq.mpr h).symm)
  rw [PMF.map_apply,tsum_fintype,sum_eq_single (E.symm y) single (fun h => (h (mem_univ _)).elim),
    E.apply_symm_apply,ite_eq_left rfl,PMF.uniformOfFintype_apply,PMF.uniformOfFintype_apply,Fintype.card_congr E]

variable {k n : ℕ} {g : ℝ} (V : Fin (k+1) → Coordinate n g) (P : Paths V)

theorem original_letter_law (j : ℕ) :
    (groupLaw V (state V P j)).toMeasure.map (unitEquiv V P j) =
      (Prefix.strideLaw (cuts V P 1) (probabilities V P) j).toMeasure := by
  classical
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _)]
  apply congrArg PMF.toMeasure
  simp only [groupLaw,law,Prefix.strideLaw,probabilities,choiceLaw,wordLaw_uniform]
  exact uniform_equiv _

theorem original_scalar_law (e : Fin (k+1) → ℝ) (β : ℝ) :
    fullScalarLaw β (fun j => groupDigit V e (state V P j)) (fun j => groupLaw V (state V P j)) =
      fullScalarLaw β (Signed.digit V P 1 e) (Prefix.strideLaw (cuts V P 1) (probabilities V P)) :=
  scalar_push _ _ _ _ _ (fun j w => unitEquiv V P j w) (original_letter_law V P) (group_digit_eq V P e)

end
end BanajiYu.Signed.Tick.Letters

#print axioms BanajiYu.Signed.Tick.Letters.original_letter_law
#print axioms BanajiYu.Signed.Tick.Letters.original_scalar_law
