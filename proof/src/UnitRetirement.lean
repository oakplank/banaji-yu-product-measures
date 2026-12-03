import OriginalTick
import SlotTrace

/-! Credit a thick translation exactly on its retiring tick, with the
current orientation and age. Every finite discounted sum then agrees with
the original completed-word prefix. -/
namespace BanajiYu.Signed.Tick
open Finset Prefix
noncomputable section
variable {ι : Type*} [Fintype ι] {S : System ι} {n : ℕ} {g : ℝ} {L : Lattice S n g}

def unitAge (P : Path L) (j : ℕ) := j+P.age-elapsed P (cut P 1 j)

omit [Fintype ι] in
private lemma timing (P : Path L) (j : ℕ) :
    elapsed P (cut P 1 j) ≤ j+P.age ∧ j+P.age < elapsed P (cut P 1 j+1) := by
  simpa only [Nat.mul_one] using cut_spec P 1 j

def unitSlot (P : Path L) (j : ℕ) : Slot L.ticks :=
  ⟨P.rule (cut P 1 j),⟨unitAge P j,by
    have h := timing P j
    rw [elapsed_succ] at h
    unfold unitAge
    omega⟩,orientation P (cut P 1 j)⟩

def contribution (s : Slot L.ticks) (w : Word ι n) :=
  if s.2.1.val+1 < L.ticks s.1 then 0
  else (if s.2.2 then (-1:ℝ) else 1)*Real.exp ((s.2.1.val:ℝ)*g)*thickOffset (S := S) s.1 w

omit [Fintype ι] in
theorem slot_at_tick (P : Path L) (j : ℕ) : embed (unitSlot P j) = (atTick P j).1 := rfl

omit [Fintype ι] in
theorem amplitude_at_tick (P : Path L) (j : ℕ) :
    let k := cut P 1 j
    Real.exp (-(j:ℝ)*g)*((if orientation P k then (-1:ℝ) else 1)*Real.exp ((unitAge P j:ℝ)*g)) =
        sign P*Real.exp (ageTime P)*weight P k := by
  let k := cut P 1 j
  let δ : ℝ := if orientation P k then -1 else 1
  have discount : Real.exp (-(j:ℝ)*g)*Real.exp ((unitAge P j:ℝ)*g) = Real.exp (ageTime P)*|weight P k| := by
    rw [weight_abs,time_eq,← Real.exp_add,← Real.exp_add]
    congr 1
    simp only [k,unitAge,Nat.cast_sub (timing P j).1,Nat.cast_add,ageTime]
    ring
  change Real.exp (-(j:ℝ)*g)*(δ*Real.exp _) = _
  calc
    _ = δ*(Real.exp (-(j:ℝ)*g)*Real.exp ((unitAge P j:ℝ)*g)) := by ring
    _ = Real.exp (ageTime P)*(δ*|weight P k|) := by rw [discount]; ring
    _ = _ := by rw [← show sign P*weight P k = δ*|weight P k| from physical_orientation P k]; ring

theorem completed_prefix {q : ℕ} (P : Path L) (u : Signed.History (q := q) P) (m : ℕ) :
    (∑ j ∈ range m, Real.exp (-(j:ℝ)*g)*contribution (unitSlot P j) (u (cut P 1 j)).val) =
       sign P*Real.exp (ageTime P)*∑ r ∈ range (cut P 1 m),weight P r*thickOffset (S := S) (P.rule r) (u r).val := by
  induction m with
  | zero => simp [cut_zero]
  | succ m ih =>
    let k := cut P 1 m
    have next := retire_cut P m
    change cut P 1 (m+1) = if m+P.age+1 < elapsed P (k+1) then k else k+1 at next
    have time := timing P m
    have test : (unitAge P m+1 < L.ticks (P.rule k)) ↔ m+P.age+1 < elapsed P (k+1) := by
      rw [elapsed_succ]
      change (m+P.age-elapsed P k+1 < L.ticks (P.rule k)) ↔ _
      change elapsed P k ≤ m+P.age ∧ _ at time
      omega
    rw [sum_range_succ,ih,next]
    by_cases stay : m+P.age+1 < elapsed P (k+1)
    · have ss := test.mpr stay
      simp only [ite_eq_left stay,contribution,unitSlot]
      change _ + _*(if unitAge P m+1 < L.ticks (P.rule k) then 0 else _) = _
      rw [ite_eq_left ss,mul_zero,add_zero]
    · have retire := mt test.mp stay
      rw [ite_eq_right stay,sum_range_succ,mul_add]
      refine congrArg (fun v : ℝ => sign P*Real.exp (ageTime P)*(∑ r ∈ range k,weight P r*thickOffset (S := S) (P.rule r) (u r).val)+v) ?_
      unfold contribution
      change _*(if unitAge P m+1 < L.ticks (P.rule k) then 0 else _) = _
      rw [ite_eq_right retire]
      have amp := amplitude_at_tick P m
      change Real.exp (-(m:ℝ)*g)*(((if orientation P k then -1 else 1)*Real.exp ((unitAge P m:ℝ)*g))*_) = _
      rw [← mul_assoc,amp]
      exact mul_assoc (sign P*Real.exp (ageTime P)) (weight P k) (thickOffset (S := S) (P.rule k) (u k).val)

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.slot_at_tick
#print axioms BanajiYu.Signed.Tick.amplitude_at_tick
#print axioms BanajiYu.Signed.Tick.completed_prefix
