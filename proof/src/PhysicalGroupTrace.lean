import SlotTrace
import HistoryMatrix
import JointClock

/-! The product matrix of signed clocks equals the endpoint law of their
actual tick histories. The trace retains all states between stride boundaries. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory Markov Trace
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]
abbrev GSlot (L : ∀ i,R i → ℕ) := (i : I) → Slot (L i)
abbrev GHistory (L : ∀ i,R i → ℕ) (n : ℕ) := (i : I) → Trace.History (Slot (L i)) n
abbrev GFuture (R : I → Type*) := (i : I) → ℕ → R i

def groupFuture (Q : ∀ i,PMF (R i)) := Measure.pi fun i => future (Q i)

def groupVisit (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
    (n : ℕ) (z : GSlot L × GFuture R) : GHistory L n × GFuture R :=
  collect (fun i => visit (slotMove (L i) (hp i) (flip i)) n (z.1 i,z.2 i))

def groupHistoryLaw (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
    (n : ℕ) (s : GSlot L) : Measure (GHistory L n) :=
  Measure.pi fun i => historyLaw (slotStep (Q i) (L i) (hp i) (flip i)) n (s i)

def last {L : ∀ i,R i → ℕ} {n : ℕ} (h : GHistory L n) : GSlot L := fun i => (h i).2

omit [Fintype I] [DecidableEq I] [∀ i,DecidableEq (R i)] in
theorem measurable_group_visit (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool) (n : ℕ) :
    Measurable (groupVisit L hp flip n) := by
  let m (i : I) : Measurable (fun z : GSlot L × GFuture R => visit (slotMove (L i) (hp i) (flip i)) n (z.1 i,z.2 i)) :=
    (measurable_visit _ (measurable_slot_move _ _ _) n).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact (Measurable.of_eval fun i => measurable_fst.comp (m i)).prodMk (Measurable.of_eval fun i => measurable_snd.comp (m i))

instance group_history_probability (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
    (n : ℕ) (s : GSlot L) : IsProbabilityMeasure (groupHistoryLaw Q L hp flip n s) := by
  let inst (i : I) := history_probability (slotStep (Q i) (L i) (hp i) (flip i)) (slot_probability _ _ _ _) n (s i)
  unfold groupHistoryLaw
  infer_instance

instance group_future_probability (Q : ∀ i,PMF (R i)) : IsProbabilityMeasure (groupFuture Q) := by
  unfold groupFuture
  infer_instance

omit [DecidableEq I] [∀ i,DecidableEq (R i)] in
theorem group_visit_law (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
    (n : ℕ) (s : GSlot L) :
    (groupFuture Q).map (fun w => groupVisit L hp flip n (s,w)) = (groupHistoryLaw Q L hp flip n s).prod (groupFuture Q) := by
  let P := fun i => future (Q i)
  let D := fun i => historyLaw (slotStep (Q i) (L i) (hp i) (flip i)) n (s i)
  let inst (i : I) : IsProbabilityMeasure (D i) := history_probability _ (slot_probability _ _ _ _) n (s i)
  have one (i : I) : MeasurePreserving (fun w => visit (slotMove (L i) (hp i) (flip i)) n (s i,w)) (P i) ((D i).prod (P i)) :=
    ⟨(measurable_visit _ (measurable_slot_move _ _ _) n).comp (measurable_const.prodMk measurable_id),
      original_trace (P i) _ (measurable_slot_move _ _ _) _ (slot_probability _ _ _ _) (conditional_slot_move _ _ _ _) n (s i)⟩
  exact ((collect_preserving D P).comp (measurePreserving_pi P _ one)).map_eq

omit [DecidableEq I] in
theorem group_visit_endpoint (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
    (n : ℕ) (s t : GSlot L) :
    (groupHistoryLaw Q L hp flip n s).real (last ⁻¹' {t}) = groupStep Q L flip n s t := by
  classical
  let K := fun i => slotStep (Q i) (L i) (hp i) (flip i)
  let D := fun i => historyLaw (K i) n (s i)
  let inst (i : I) : IsProbabilityMeasure (D i) := history_probability _ (slot_probability _ _ _ _) n (s i)
  have event : last (n := n) ⁻¹' ({t} : Set (GSlot L)) = Set.univ.pi (fun i => Prod.snd ⁻¹' ({t i} : Set (Slot (L i)))) := by
    ext v
    change (last v=t) ↔ _
    simp [Set.mem_pi,last,funext_iff]
  have entry (i : I) : (D i).real (Prod.snd ⁻¹' {t i}) = iterate (matrix (Q i) (L i) (flip i)) n (s i) (t i) := by
    have h := history_endpoint (K i) (slot_probability _ _ _ _) n (s i) (t i)
    simpa only [K,slot_step_real] using h
  change (Measure.pi D (last ⁻¹' {t})).toReal = _
  rw [event,Measure.pi_pi,ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => entry i

omit [∀ i,MeasurableSingletonClass (R i)] in
theorem group_step_power (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (flip : ∀ i,R i → Bool) (p m : ℕ) (s t : GSlot L) :
    iterate (groupStep Q L flip p) m s t = groupStep Q L flip (m*p) s t := by
  classical
  induction m generalizing t with
  | zero =>
    by_cases h : s=t
    · simp [h,groupStep,iterate]
    · obtain ⟨i,ne⟩ : ∃ i,s i ≠ t i := Function.ne_iff.mp h
      simp only [iterate,h,ite_false,Nat.zero_mul,groupStep]
      exact (prod_eq_zero (mem_univ i) (ite_eq_right ne)).symm
  | succ m ih =>
    change (∑ u,iterate (groupStep Q L flip p) m s u*groupStep Q L flip p u t) = _
    simp_rw [ih]
    unfold groupStep
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (u : Slot (L i)) => iterate (matrix (Q i) (L i) (flip i)) (m*p) (s i) u *
      iterate (matrix (Q i) (L i) (flip i)) p u (t i)),Nat.succ_mul]
    exact prod_congr rfl fun i _ => (iterate_add _ (m*p) p (s i) (t i)).symm

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.measurable_group_visit
#print axioms BanajiYu.Signed.Tick.group_visit_law
#print axioms BanajiYu.Signed.Tick.group_visit_endpoint
#print axioms BanajiYu.Signed.Tick.group_step_power
