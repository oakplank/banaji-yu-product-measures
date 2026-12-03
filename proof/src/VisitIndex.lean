import ClockExtraction
import UnitRetirement

/-! Recover the actual physical tick at any index in a finite visit. -/
namespace BanajiYu.Signed.Tick
open Trace Mark Stage Extraction
noncomputable section

theorem visit_index {S W : Type*} (move : S × W → S × W) (n : ℕ) (z : S × W) (i : Fin n) :
    (visit move n z).1.1 i = (move^[i.val] z).1 := by
  induction n generalizing z with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (move z) j

theorem visit_end {S W : Type*} (move : S × W → S × W) (n : ℕ) (z : S × W) :
    ((visit move n z).1.2,(visit move n z).2) = move^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact ih (move z)

theorem run_slot {J : Type*} {S : System J} {n : ℕ} {g : ℝ} {L : Lattice S n g} (P : Path L) (j : ℕ) :
    (slotMove L.ticks L.pos (turn (S := S)))^[j] (unitSlot P 0,(atTick P 0).2) =
      (unitSlot P j,(atTick P j).2) := by
  let F := slotMove L.ticks L.pos (turn (S := S))
  let E : (Slot L.ticks × (ℕ → Rule J n)) → World (Rule J n) := Prod.map embed id
  have left (z : Slot L.ticks × (ℕ → Rule J n)) : Prod.map (recover L.pos) id (E z) = z :=
    Prod.ext (recover_embed L.pos z.1) rfl
  have inj : Function.Injective E := fun x y h => (left x).symm.trans ((congrArg (Prod.map (recover L.pos) id) h).trans (left y))
  have step (t : ℕ) : F (unitSlot P t,(atTick P t).2) = (unitSlot P (t+1),(atTick P (t+1)).2) := by
    apply inj
    exact (physical_slot_move _ _ _ _).trans (advance_atTick P t)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    exact step j

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.visit_index
#print axioms BanajiYu.Signed.Tick.visit_end
#print axioms BanajiYu.Signed.Tick.run_slot
