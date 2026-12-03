import VisitIndex

/-! Every kept history records the original states at the specified physical
times, even after earlier blocks have been erased. -/
namespace BanajiYu.Signed.Tick.Extraction
open Trace Mark Stage
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
  [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]
variable (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
  (p : ℕ) (hub : GSlot L)

abbrev macroRead (b ℓ : ℕ) :=
  (read Q L hp flip p hub (ℓ*p) (entire Q L flip p hub)) ∘
    (read Q L hp flip p hub (b*p) (finish Q L flip p hub))

theorem stage_end (hq : ∀ i r,0<Q i r) (m : ℕ) (z : C Q L flip p hub × GFuture R) (i : I) :
    let y := read Q L hp flip p hub (m*p) (finish Q L flip p hub) z
    (y.1.val i,y.2 i) = (slotMove (L i) (hp i) (flip i))^[m*p] (z.1.val i,z.2 i) := by
  change ((finish Q L flip p hub (groupVisit L hp flip (m*p) (z.1.val,z.2)).1).val i,_) = _
  rw [true_finish Q L hp flip p hub hq m z.1 z.2]
  exact visit_end _ _ _

theorem macro_end (hq : ∀ i r,0<Q i r) (b ℓ : ℕ) (z : C Q L flip p hub × GFuture R) (i : I) :
    let y := macroRead Q L hp flip p hub b ℓ z
    (y.1.2.val i,y.2 i) = (slotMove (L i) (hp i) (flip i))^[b*p+ℓ*p] (z.1.val i,z.2 i) := by
  let w := read Q L hp flip p hub (b*p) (finish Q L flip p hub) z
  have end' := stage_end Q L hp flip p hub hq ℓ w i
  calc
    _ = (slotMove (L i) (hp i) (flip i))^[ℓ*p] (w.1.val i,w.2 i) := end'
    _ = _ := by rw [show (w.1.val i,w.2 i) = _ from stage_end Q L hp flip p hub hq b z i,
      Nat.add_comm (b*p),Function.iterate_add_apply]

theorem macro_index (hq : ∀ i r,0<Q i r) (b ℓ : ℕ) (z : C Q L flip p hub × GFuture R) (i : I) (j : Fin (ℓ*p)) :
    (((macroRead Q L hp flip p hub b ℓ z).1.1 i).1 j) =
      ((slotMove (L i) (hp i) (flip i))^[b*p+j.val] (z.1.val i,z.2 i)).1 := by
  let w := read Q L hp flip p hub (b*p) (finish Q L flip p hub) z
  calc
    _ = ((slotMove (L i) (hp i) (flip i))^[j.val] (w.1.val i,w.2 i)).1 := visit_index _ _ _ _
    _ = _ := by rw [show (w.1.val i,w.2 i) = _ from stage_end Q L hp flip p hub hq b z i,
      Nat.add_comm (b*p),Function.iterate_add_apply]

theorem payload_index (hq : ∀ i r,0<Q i r) (b ℓ t : ℕ) (z : C Q L flip p hub × GFuture R) (i : I) (j : Fin (ℓ*p)) :
    ((labels (macroRead Q L hp flip p hub b ℓ) z t i).1 j) =
      ((slotMove (L i) (hp i) (flip i))^[t*(b*p+ℓ*p)+(b*p+j.val)] (z.1.val i,z.2 i)).1 := by
  induction t generalizing z with
  | zero => simpa only [labels,output,Nat.zero_mul,Nat.zero_add] using macro_index Q L hp flip p hub hq b ℓ z i j
  | succ t ih =>
    let y := macroRead Q L hp flip p hub b ℓ z
    let N := b*p+ℓ*p
    have end' := macro_end Q L hp flip p hub hq b ℓ z i
    change (y.1.2.val i,y.2 i) = (slotMove (L i) (hp i) (flip i))^[N] (z.1.val i,z.2 i) at end'
    calc
      _ = ((slotMove (L i) (hp i) (flip i))^[t*N+(b*p+j.val)] (y.1.2.val i,y.2 i)).1 := ih (y.1.2,y.2)
      _ = _ := by rw [end',show (t+1)*N+(b*p+j.val) = (t*N+(b*p+j.val))+N by rw [Nat.succ_mul]; omega,
        Function.iterate_add_apply _ (t*N+(b*p+j.val)) N]

theorem marked_index (hq : ∀ i r,0<Q i r) (b ℓ t : ℕ) (z : C Q L flip p hub × (GFuture R × Seeds (C Q L flip p hub) (GHistory L (ℓ*p))))
    (h : GHistory L (ℓ*p)) (kept : labels (emit (macroRead Q L hp flip p hub b ℓ)) z t = some h)
    (i : I) (j : Fin (ℓ*p)) :
    (h i).1 j = ((slotMove (L i) (hp i) (flip i))^[t*(b*p+ℓ*p)+(b*p+j.val)] (z.1.val i,z.2.1 i)).1 := by
  rcases kept_is_original (macroRead Q L hp flip p hub b ℓ) t z with e | e
  · rw [e] at kept
    contradiction
  · rw [e] at kept
    rw [← Option.some.inj kept]
    exact payload_index Q L hp flip p hub hq b ℓ t (z.1,z.2.1) i j

end
end BanajiYu.Signed.Tick.Extraction

#print axioms BanajiYu.Signed.Tick.Extraction.stage_end
#print axioms BanajiYu.Signed.Tick.Extraction.macro_end
#print axioms BanajiYu.Signed.Tick.Extraction.payload_index
#print axioms BanajiYu.Signed.Tick.Extraction.marked_index
