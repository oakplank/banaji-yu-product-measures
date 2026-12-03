import TickLetters
import PhysicalGroupTrace

/-! Reindex every admissible unit-tick tuple into the original stride tuple.
The scalar digit and its exponential separation agree exactly. -/
namespace BanajiYu.Signed.Tick.Letters
open Finset Prefix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {S : System ι} {n : ℕ} {g : ℝ} {L : Lattice S n g}

omit [Fintype ι] in
private lemma orientation_ratio (P : Path L) (k : ℕ) :
    sign P*(weight P k / |weight P k|) = (if orientation P k then -1 else 1) := by
  have nz := (weight_abs P k).trans_ne (Real.exp_pos _).ne'
  rw [← mul_div_assoc]
  exact (div_eq_iff nz).mpr (physical_orientation P k)

omit [Fintype ι] in
private lemma unit_exponent (P : Path L) (j : ℕ) :
    (j:ℝ)*(1*g)+ageTime P-Prefix.cumulative (duration P) (cut P 1 j) = (unitAge P j:ℝ)*g := by
  have h : elapsed P (cut P 1 j) ≤ j+P.age := by simpa only [Nat.mul_one] using (cut_spec P 1 j).1
  rw [time_eq,unitAge,Nat.cast_sub h,Nat.cast_add]
  unfold ageTime
  ring

theorem unit_digit {q : ℕ} (P : Path L) (j : ℕ) (w : Pick q (unitSlot P j)) :
    digit (unitSlot P j) w =
      ∑ a : Fin (cut P 1 (j+1)-cut P 1 j),
        Real.exp ((j:ℝ)*(1*g)+ageTime P-Prefix.cumulative (duration P) (cut P 1 j+a.val)) *
          translation P (cut P 1 j+a.val) (originalEquiv q P j w a) := by
  let s := unitSlot P j
  let e := finCongr (count_cut P j)
  apply Fintype.sum_equiv e
  intro i
  have bound : count s ≤ 1 := by unfold count; split <;> omega
  have iz : (e i).val = 0 := by change i.val=0; have hi : i.val < count s := i.isLt; omega
  have raw : (originalEquiv q P j w (e i)).val = (w i).val := by
    change (w (e.symm (e i))).val = _
    rw [e.symm_apply_apply]
  unfold translation
  rw [raw,iz,Nat.add_zero,unit_exponent,orientation_ratio]
  change (if orientation P (cut P 1 j) then -1 else 1)*Real.exp ((unitAge P j:ℝ)*g)*thickOffset (S := S) (P.rule (cut P 1 j)) (w i).val = _
  ring

variable {k : ℕ} (C : Fin k → Coordinate n g)

abbrev GroupState := GSlot (fun i => (C i).lattice.ticks)
abbrev state (P : Paths C) (j : ℕ) : GroupState C := fun i => unitSlot (P i) j
abbrev GroupPick (s : GroupState C) := (i : Fin k) → Pick (C i).q (s i)
def groupDigit (e : Fin k → ℝ) (s : GroupState C) (w : GroupPick C s) := ∑ i,e i*digit (s i) (w i)
def groupLaw (s : GroupState C) : PMF (GroupPick C s) := wordLaw (fun i => law (C i).q (s i))

def unitEquiv (P : Paths C) (j : ℕ) : GroupPick C (state C P j) ≃ Signed.Tuple C P 1 j :=
  Equiv.piCongrRight (fun i => originalEquiv (C i).q (P i) j)

theorem group_digit_eq (P : Paths C) (e : Fin k → ℝ) (j : ℕ) (w : GroupPick C (state C P j)) :
    groupDigit C e (state C P j) w = Signed.digit C P 1 e j (unitEquiv C P j w) := by
  unfold groupDigit Signed.digit Prefix.strideDigit
  apply sum_congr rfl
  intro i _
  change e i * digit (unitSlot (P i) j) (w i) = _
  rw [unit_digit (q := (C i).q) (P i) j (w i),Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc,Nat.cast_one]
  rfl

theorem physical_unit_gap (P : Paths C) (e : Fin k → ℝ) (D : ℝ) (h : ExponentialGap g D (Signed.digit C P 1 e)) :
    ExponentialGap g D (fun j => groupDigit C e (state C P j)) := by
  filter_upwards [h] with m hm
  intro u v ne
  let E := Equiv.piCongrRight (fun j : Fin m => unitEquiv C P j)
  have gap := hm (E u) (E v) (E.injective.ne ne)
  let b := Real.exp (-g)
  let d := fun j => groupDigit C e (state C P j)
  change _ ≤ |prefixValue b (Signed.digit C P 1 e) m (E u)-prefixValue b (Signed.digit C P 1 e) m (E v)| at gap
  change _ ≤ |prefixValue b d m u-prefixValue b d m v|
  have eqn (w) : prefixValue b d m w =
      prefixValue b (Signed.digit C P 1 e) m (E w) := by
    unfold prefixValue
    exact sum_congr rfl fun j _ => congrArg (_ * ·) (group_digit_eq C P e j (w j))
  rwa [eqn,eqn]

end
end BanajiYu.Signed.Tick.Letters

#print axioms BanajiYu.Signed.Tick.Letters.unit_digit
#print axioms BanajiYu.Signed.Tick.Letters.group_digit_eq
#print axioms BanajiYu.Signed.Tick.Letters.physical_unit_gap
