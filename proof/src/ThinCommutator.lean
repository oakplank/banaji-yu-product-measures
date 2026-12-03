import RealPresentation

/-! Positive original branching forces two original letters whose exchange
changes the translation and preserves the scale. -/
namespace BanajiYu.Signed.Thin
open Finset MeasureTheory RealClock
open scoped ENNReal
noncomputable section
variable {ι : Type*} (S : System ι)

def shiftDifference (a b : ι) := (S.map a).eval (S.map b).shift-(S.map b).eval (S.map a).shift

def flipWord (u : Word ι 2) : Word ι 2 := ![u 1,u 0]

theorem flip_involution : Function.Involutive (flipWord (ι := ι)) := by
  intro u
  funext i
  fin_cases i <;> rfl

theorem two_eval (u : Word ι 2) (x : ℝ) :
    (wordMap S u).eval x=(S.map (u 0)).eval ((S.map (u 1)).eval x) := by
  simp [wordMap,List.ofFn_succ,composition,Aff.outer,Aff.eval]
  ring

theorem exchanged_shift (u : Word ι 2) (x : ℝ) :
    (wordMap S u).eval x-(wordMap S (flipWord u)).eval x=shiftDifference S (u 0) (u 1) := by
  rw [two_eval,two_eval]
  change (S.map (u 0)).eval ((S.map (u 1)).eval x)-(S.map (u 1)).eval ((S.map (u 0)).eval x)=_
  simp only [shiftDifference,Aff.eval]
  ring

theorem exchanged_scale (u : Word ι 2) : (wordMap S (flipWord u)).scale=(wordMap S u).scale := by
  simp [wordMap,List.ofFn_succ,composition,Aff.outer,flipWord,mul_comm]

theorem fixed_of_zero (a : ι) (zero : ∀ i,shiftDifference S a i=0) :
    ∃ c : ℝ,∀ i,(S.map i).eval c=c := by
  let c := (S.map a).shift/(1-(S.map a).scale)
  refine ⟨c,?_⟩
  have h : 1-(S.map a).scale ≠ 0 := sub_ne_zero.mpr (abs_lt.mp (S.contract a)).2.ne'
  intro i
  have z := zero i
  dsimp only [shiftDifference,Aff.eval] at z
  dsimp only [c,Aff.eval]
  field_simp
  linarith

theorem composition_fixed {c : ℝ} (fix : ∀ i,(S.map i).eval c=c) (l : List ι) :
    (composition S l).eval c=c := by
  induction l with
  | nil => simp [composition,Aff.eval]
  | cons i r ih => rw [composition,Aff.eval_outer,ih,fix]

variable [Fintype ι] {n : ℕ}

theorem choice_subsingleton (q : ℕ) (R : Rule ι n) {c : ℝ} (fix : ∀ i,(S.map i).eval c=c) :
    Subsingleton (Choice S q R) := by
  constructor
  intro u v
  have lab := u.prop.trans v.prop.symm
  have ht : kind u.val=kind v.val := congrArg Label.counts lab
  have sc := scale_eq_of_type S ht
  have f1 := composition_fixed S fix (List.ofFn u.val)
  have f2 := composition_fixed S fix (List.ofFn v.val)
  change (wordMap S u.val).shift+(wordMap S u.val).scale*c=c at f1
  change (wordMap S v.val).shift+(wordMap S v.val).scale*c=c at f2
  rw [sc] at f1
  have sh : (wordMap S u.val).shift=(wordMap S v.val).shift := by linarith
  exact Subtype.ext (rank_unique S ht (by simp only [cell,sh,sc]) (congrArg Label.position lab))

theorem original_noncommuting {k : ℕ} (C : Fin k → RealClock.Coordinate n) (p : RealClock.Weights C) (i : Fin k)
    (pos : 0 < meanReward C p i) : ∃ a b,shiftDifference (C i).sys a b ≠ 0 := by
  by_contra! zero
  let a := Classical.choose (p i).support_nonempty
  obtain ⟨c,fix⟩ := fixed_of_zero (C i).sys a (zero a)
  have every (R : Rule (Fin (C i).size) n) : RealClock.reward C i R=0 := by
    let := choice_subsingleton (C i).sys (C i).q R fix
    let _unique : Unique (Choice (C i).sys (C i).q R) := ⟨⟨reference _ _ R⟩,fun _ => Subsingleton.elim ..⟩
    simp only [RealClock.reward,Fintype.card_unique,Nat.cast_one,Real.log_one]
  have eqn : meanReward C p i=0 := by simp only [meanReward,every,integral_zero]
  linarith

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.exchanged_shift
#print axioms BanajiYu.Signed.Thin.exchanged_scale
#print axioms BanajiYu.Signed.Thin.original_noncommuting
