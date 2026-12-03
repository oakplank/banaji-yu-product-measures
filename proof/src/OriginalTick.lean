import TickPath
import OriginalLattice

/-! The measure-preserving clock and the signed prefix proof use identical
renewal times, internal ages and orientations along each original rule path. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal BigOperators
noncomputable section
variable {ι : Type*} {S : System ι} {n : ℕ} {g : ℝ} {L : Lattice S n g}

def turn (r : Rule ι n) : Bool := decide (slope S r < 0)
def orientation (P : Path L) : ℕ → Bool
  | 0 => P.reflected
  | k+1 => orientation P k ^^ turn (S := S) (P.rule k)

def atTick (P : Path L) (m : ℕ) : World (Rule ι n) :=
  let k := cut P 1 m
  ((P.rule k, m+P.age - elapsed P k,orientation P k),fun j => P.rule (k+(j+1)))

private lemma cut_unique (P : Path L) (m k : ℕ)
    (lo : elapsed P k ≤ m+P.age) (hi : m+P.age < elapsed P (k+1)) : cut P 1 m = k := by
  have h := cut_spec P 1 m
  simp only [Nat.mul_one] at h
  have mono := (elapsed_strict P).monotone
  apply le_antisymm
  · by_contra! he
    have := mono (show k+1 ≤ cut P 1 m by omega)
    omega
  · by_contra! he
    have := mono (show cut P 1 m+1 ≤ k by omega)
    omega

theorem advance_atTick (P : Path L) (m : ℕ) :
    advance L.ticks (turn (S := S)) (atTick P m) = atTick P (m+1) := by
  let k := cut P 1 m
  have spec := cut_spec P 1 m
  change elapsed P k ≤ m*1+P.age ∧ m*1+P.age < elapsed P (k+1) at spec
  rw [Nat.mul_one] at spec
  have dur := elapsed_succ P k
  have stepPos := L.pos (P.rule (k+1))
  by_cases stay : m+P.age-elapsed P k+1 < L.ticks (P.rule k)
  · have same : cut P 1 (m+1) = k := cut_unique P _ _ (by omega) (by omega)
    have age : m+P.age-elapsed P k+1 = m+1+P.age-elapsed P k := by omega
    change (if m+P.age-elapsed P k+1 < L.ticks (P.rule k) then _ else _) = _
    rw [ite_eq_left stay]
    simp only [atTick,same]
    change ((P.rule k,m+P.age-elapsed P k+1,orientation P k),fun j => P.rule (k+(j+1))) = _
    rw [age]
  · have end' : m+1+P.age = elapsed P (k+1) := by omega
    have same : cut P 1 (m+1) = k+1 :=
      cut_unique P _ _ end'.ge (by rw [end',elapsed_succ P (k+1)]; omega)
    change (if m+P.age-elapsed P k+1 < L.ticks (P.rule k) then _ else _) = _
    rw [ite_eq_right stay]
    simp only [atTick,same,end',Nat.sub_self,orientation]
    congr 1
    funext j
    congr 1
    omega

theorem iterated_cut (P : Path L) (p m : ℕ) :
    (advance L.ticks (turn (S := S)))^[m*p] (atTick P 0) =
      ((P.rule (cut P p m),m*p+P.age-elapsed P (cut P p m),orientation P (cut P p m)),
        fun j => P.rule (cut P p m+(j+1))) := by
  have all (t : ℕ) : (advance L.ticks (turn (S := S)))^[t] (atTick P 0) = atTick P t := by
    induction t with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,advance_atTick]
  have same : cut P p m = cut P 1 (m*p) := by
    apply Eq.symm
    exact cut_unique P _ _ (cut_spec P p m).1 (cut_spec P p m).2
  rw [all,atTick,← same]

theorem physical_orientation (P : Path L) (k : ℕ) :
    sign P * weight P k = (if orientation P k then -1 else 1)*|weight P k| := by
  induction k with
  | zero => cases h : P.reflected <;> simp [weight,sign,orientation,h]
  | succ k ih =>
    rw [weight_succ,← mul_assoc,ih,abs_mul]
    by_cases h : slope S (P.rule k) < 0
    · cases e : orientation P k <;> simp [orientation,e,turn,h,abs_of_neg h]
    · cases e : orientation P k <;> simp [orientation,e,turn,h,abs_of_nonneg (le_of_not_gt h)]

/-- The rule law and clock of the actual finite original lattice presentation. -/
theorem presentation_stationary {μ : Measure ℝ} (A : LatticePresentation g μ) (n : ℕ) :
    let C := coordinateOf A.sys n g A.ticks A.tick_positive A.contraction
    let Q := rawRuleLaw (symbolLaw A) n
    let law := (stationary Q C.lattice.ticks).prod (future Q)
    MeasurePreserving (advance C.lattice.ticks (turn (S := C.sys))) law law ∧
      (law.restrict (fresh Set.univ ×ˢ Set.univ)).map path =
        stationary Q C.lattice.ticks (fresh Set.univ) • future Q ∧
      0 < stationary Q C.lattice.ticks (fresh Set.univ) := by
  let C := coordinateOf A.sys n g A.ticks A.tick_positive A.contraction
  exact ⟨stationary_path _ _ C.lattice.pos _,fresh_rule_path _ _ C.lattice.pos,stationary_fresh_pos _ _ C.lattice.pos⟩

/-- At a unit tick, the cut changes exactly when the current rule retires. -/
theorem retire_cut (P : Path L) (j : ℕ) :
    let k := cut P 1 j
    cut P 1 (j+1) = if j+P.age+1 < elapsed P (k+1) then k else k+1 := by
  let k := cut P 1 j
  change cut P 1 (j+1) = if j+P.age+1 < elapsed P (k+1) then k else k+1
  have bound := cut_spec P 1 j
  change elapsed P k ≤ j*1+P.age ∧ j*1+P.age < elapsed P (k+1) at bound
  simp only [Nat.mul_one] at bound
  by_cases stay : j+P.age+1 < elapsed P (k+1)
  · rw [ite_eq_left stay]
    exact cut_unique P (j+1) k (by omega) (by omega)
  · rw [ite_eq_right stay]
    have later : elapsed P (k+1) < elapsed P (k+1+1) := (elapsed_strict P) (Nat.lt_succ_self (k+1))
    exact cut_unique P (j+1) (k+1) (by omega) (by omega)

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.advance_atTick
#print axioms BanajiYu.Signed.Tick.iterated_cut
#print axioms BanajiYu.Signed.Tick.physical_orientation
#print axioms BanajiYu.Signed.Tick.presentation_stationary
#print axioms BanajiYu.Signed.Tick.retire_cut
