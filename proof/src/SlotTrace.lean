import JointTrace
import ClockTrips

/-! Encode the actual tick on finite legal states. Every encoded trajectory,
including every intermediate tick, embeds back into the physical trajectory. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory Trace
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

instance slot_single (L : R → ℕ) : MeasurableSingletonClass (Slot L) where
  measurableSet_singleton s := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro r
    exact (Set.to_countable ((Sigma.mk r) ⁻¹' {s})).measurableSet

def recover {L : R → ℕ} (hp : ∀ r,0 < L r) (x : State R) : Slot L :=
  if h : x.2.1 < L x.1 then ⟨x.1,⟨x.2.1,h⟩,x.2.2⟩ else freshSlot hp x.1 x.2.2

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem recover_embed {L : R → ℕ} (hp : ∀ r,0 < L r) (s : Slot L) : recover hp (embed s) = s := by
  rcases s with ⟨r,a,b⟩
  simp [recover,embed,a.isLt]

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
private lemma embed_recover {L : R → ℕ} (hp : ∀ r,0 < L r) (x : State R) (h : x.2.1 < L x.1) :
    embed (recover hp x) = x := by
  rw [recover,dite_eq_left h]
  rfl

def slotStep (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (s : Slot L) :=
  (step Q L flip (embed s)).map (recover hp)

def slotMove (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (z : Slot L × (ℕ → R)) :=
  Prod.map (recover hp) id (advance L flip (Prod.map embed id z))

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem physical_slot_move (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (z : Slot L × (ℕ → R)) :
    Prod.map embed id (slotMove L hp flip z) = advance L flip (Prod.map embed id z) := by
  let x := advance L flip (Prod.map embed id z)
  have legal : x.1.2.1 < L x.1.1 := by
    dsimp only [x,advance]
    split
    · assumption
    · exact hp _
  exact Prod.ext (embed_recover hp x.1 legal) rfl

theorem measurable_slot_move (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) : Measurable (slotMove L hp flip) :=
  ((measurable_of_countable (recover hp)).prodMap measurable_id).comp
    ((measurable_advance L flip).comp ((measurable_of_finite (embed (L := L))).prodMap measurable_id))

theorem slot_probability (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (s : Slot L) :
    IsProbabilityMeasure (slotStep Q L hp flip s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr (step_prob _ _ _ _)

theorem slot_step_real (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (s t : Slot L) :
    (slotStep Q L hp flip s).real {t} = matrix Q L flip s t := by
  unfold slotStep matrix Measure.real
  rw [Measure.map_apply (measurable_of_countable (recover hp)) (measurableSet_singleton _)]
  congr 1
  apply measure_congr
  filter_upwards [step_legal Q L hp flip (embed s)] with x h
  apply propext
  change (recover hp x = t) ↔ (x = embed t)
  exact ⟨fun e => (embed_recover hp x h).symm.trans (congrArg embed e),fun e => e ▸ recover_embed hp t⟩

theorem conditional_slot_move (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (s : Slot L) :
    (future Q).map (fun w => slotMove L hp flip (s,w)) = (slotStep Q L hp flip s).prod (future Q) := by
  let E := Prod.map (recover hp) (id : (ℕ → R) → (ℕ → R))
  have mE : Measurable E := (measurable_of_countable _).prodMap measurable_id
  have mv : Measurable (fun w => advance L flip (embed s,w)) :=
    (measurable_advance L flip).comp (measurable_const.prodMk measurable_id)
  let inst := step_prob Q L flip (embed s)
  calc
    _ = ((future Q).map (fun w => advance L flip (embed s,w))).map E := by rw [Measure.map_map mE mv]; rfl
    _ = _ := by
      rw [conditional_step,show E = Prod.map (recover hp) id from rfl,
        ← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id,Measure.map_id]
      rfl

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.recover_embed
#print axioms BanajiYu.Signed.Tick.physical_slot_move
#print axioms BanajiYu.Signed.Tick.measurable_slot_move
#print axioms BanajiYu.Signed.Tick.slot_probability
#print axioms BanajiYu.Signed.Tick.slot_step_real
#print axioms BanajiYu.Signed.Tick.conditional_slot_move
