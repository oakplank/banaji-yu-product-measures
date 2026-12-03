import MacroIndex
import PayloadDigits

/-! Decode the original signed clock stream from an arbitrary legal entrance
state. A kept history agrees at every unit tick with that decoded path. -/
namespace BanajiYu.Signed.Tick.Payload
open Finset Trace Mark Stage Extraction Letters
noncomputable section
variable {J : Type*} {S : System J} {n : ℕ} {g : ℝ} {L : Lattice S n g}

def source (s : Slot L.ticks) (w : ℕ → Rule J n) : Path L where
  rule j := Nat.casesOn j s.1 w
  age := s.2.1.val
  inside := s.2.1.isLt
  reflected := s.2.2

theorem source_start (s : Slot L.ticks) (w : ℕ → Rule J n) :
    (unitSlot (source s w) 0,(Tick.atTick (source s w) 0).2) = (s,w) := by
  apply Prod.ext
  · have e : embed (unitSlot (source s w) 0) = embed s := by
      rw [slot_at_tick]
      simp [Tick.atTick,cut_zero,source,orientation,embed]
    exact (recover_embed L.pos _).symm.trans ((congrArg (recover L.pos) e).trans (recover_embed L.pos s))
  · funext j
    simp [Tick.atTick,cut_zero,source]

variable {k : ℕ} (V : Fin k → Coordinate n g)
abbrev RuleAt (V : Fin k → Coordinate n g) (i : Fin k) := Rule (Fin (V i).size) n
abbrev flips : (i : Fin k) → RuleAt V i → Bool := fun i => turn (S := (V i).sys)
abbrev positive := fun i => (V i).lattice.pos
abbrev pathsFrom (s : GroupState V) (w : GFuture (RuleAt V)) : Paths V := fun i => source (s i) (w i)

local instance {K : Type*} {n : ℕ} : DecidableEq (Rule K n) := Classical.decEq _

set_option maxHeartbeats 800000 in
theorem physical_source (Q : (i : Fin k) → PMF (RuleAt V i)) (hq : ∀ i r,0 < Q i r)
    (p : ℕ) (hub : GroupState V) (b ℓ : ℕ) (s : C Q (lengths V) (flips V) p hub)
    (w : GFuture (RuleAt V)) (u : Seeds (C Q (lengths V) (flips V) p hub) (Raw V (ℓ*p))) :
    let z := labels (emit (macroRead Q (lengths V) (positive V) (flips V) p hub b ℓ)) (s,w,u)
    ∀ j h,z j=some h → ∀ a : Fin (ℓ*p),atTick V h a = state V (pathsFrom V s.val w) (j*(b*p+ℓ*p)+(b*p+a.val)) := by
  intro z j h hj a
  funext i
  have h' := marked_index Q (lengths V) (positive V) (flips V) p hub hq b ℓ j (s,w,u) h hj i a
  let P := source (L := (V i).lattice) (s.val i) (w i)
  let m := j*(b*p+ℓ*p)+(b*p+a.val)
  have clock := run_slot P m
  rw [source_start] at clock
  exact h'.trans (congrArg Prod.fst clock)

end
end BanajiYu.Signed.Tick.Payload

#print axioms BanajiYu.Signed.Tick.Payload.source_start
#print axioms BanajiYu.Signed.Tick.Payload.physical_source
