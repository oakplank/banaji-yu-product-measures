import UnitRetirement
import FiberLaw

/-! A non-retiring tick has one possible letter, the empty tuple. A retiring
tick carries exactly one original conditional thick word. -/
namespace BanajiYu.Signed.Tick.Letters
open Finset Prefix ProbabilityTheory MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] {S : System ι} {n : ℕ} {g : ℝ} {L : Lattice S n g}

def count {R : Type*} {L : R → ℕ} (s : Slot L) : ℕ := if s.2.1.val+1 < L s.1 then 0 else 1

abbrev Pick (q : ℕ) (s : Slot L.ticks) := Fin (count s) → Choice S q s.1

def law (q : ℕ) (s : Slot L.ticks) : PMF (Pick q s) := wordLaw (fun _ : Fin (count s) => choiceLaw S q s.1)

def digit {q : ℕ} (s : Slot L.ticks) (w : Pick q s) :=
  ∑ i, (if s.2.2 then (-1:ℝ) else 1)*Real.exp ((s.2.1.val:ℝ)*g)*thickOffset (S := S) s.1 (w i).val

theorem entropy (q : ℕ) (s : Slot L.ticks) : nats (law q s) =
    if s.2.1.val+1 < L.ticks s.1 then 0 else Real.log (Fintype.card (Choice S q s.1)) := by
  rw [law,nats_wordLaw,sum_const,card_univ,Fintype.card_fin,nats_choiceLaw]
  by_cases stay : s.2.1.val+1 < L.ticks s.1 <;> simp only [count,stay,ite_true,ite_false,zero_smul,one_smul]

omit [Fintype ι] in
theorem count_cut (P : Path L) (j : ℕ) :
    count (unitSlot P j) = cut P 1 (j+1)-cut P 1 j := by
  let k := cut P 1 j
  have bound := (cut_spec P 1 j).1
  change elapsed P k ≤ j*1+P.age at bound
  simp only [Nat.mul_one] at bound
  have test : unitAge P j+1 < L.ticks (P.rule k) ↔ j+P.age+1 < elapsed P (k+1) := by
    rw [elapsed_succ]
    change j+P.age-elapsed P k+1 < _ ↔ _
    omega
  have next := retire_cut P j
  change cut P 1 (j+1) = if j+P.age+1 < elapsed P (k+1) then k else k+1 at next
  change (if unitAge P j+1 < L.ticks (P.rule k) then 0 else 1) = cut P 1 (j+1)-k
  rw [next]
  by_cases h : j+P.age+1 < elapsed P (k+1) <;> simp [h,test]

theorem digit_from_history {q : ℕ} (P : Path L) (u : Signed.History (q := q) P) (j : ℕ) :
    digit (unitSlot P j) (fun _ => u (cut P 1 j)) = contribution (unitSlot P j) (u (cut P 1 j)).val := by
  let s := unitSlot P j
  change (∑ _i : Fin (count s),(if s.2.2 then (-1:ℝ) else 1)*Real.exp ((s.2.1.val:ℝ)*g)*thickOffset (S := S) s.1 (u (cut P 1 j)).val) = contribution s _
  rw [sum_const,card_univ,Fintype.card_fin]
  by_cases h : s.2.1.val+1 < L.ticks s.1 <;> simp only [count,contribution,h,ite_true,ite_false,zero_smul,one_smul]

abbrev Original (q : ℕ) (P : Path L) (j : ℕ) :=
  (v : Fin (cut P 1 (j+1)-cut P 1 j)) → Choice S q (P.rule (cut P 1 j+v))

def originalEquiv (q : ℕ) (P : Path L) (j : ℕ) : Pick q (unitSlot P j) ≃ Original q P j := by
  let s := unitSlot P j
  let e := finCongr (count_cut P j)
  have bound : count s ≤ 1 := by unfold count; split <;> omega
  have ub : cut P 1 (j+1)-cut P 1 j ≤ 1 := (count_cut P j).symm.le.trans bound
  have rule_eq (i : Fin (cut P 1 (j+1)-cut P 1 j)) : P.rule (cut P 1 j+i.val) = (unitSlot P j).1 := by
    have iz : i.val = 0 := Nat.lt_one_iff.mp (i.isLt.trans_le ub)
    rw [iz,Nat.add_zero]
    rfl
  let lab := fun r : Rule ι n => label S q r.thick
  refine ⟨fun w i => ⟨(w (e.symm i)).val,?_⟩,fun v i => ⟨(v (e i)).val,?_⟩,?_,?_⟩
  · exact (w (e.symm i)).property.trans (congrArg lab (rule_eq i).symm)
  · exact (v (e i)).property.trans (congrArg lab (rule_eq (e i)))
  · intro w
    funext i
    apply Subtype.ext
    change (w (e.symm (e i))).val = _
    rw [e.symm_apply_apply]
  · intro v
    funext i
    apply Subtype.ext
    change (v (e (e.symm i))).val = _
    rw [e.apply_symm_apply]

end
end BanajiYu.Signed.Tick.Letters

#print axioms BanajiYu.Signed.Tick.Letters.entropy
#print axioms BanajiYu.Signed.Tick.Letters.count_cut
#print axioms BanajiYu.Signed.Tick.Letters.digit_from_history
#print axioms BanajiYu.Signed.Tick.Letters.originalEquiv
