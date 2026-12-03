import PhysicalGroupTrace
import ClockSupport
import ClassLaw

/-! Read the exact original histories, then continue in the same sampled
class. The class conversion is the identity on every physical endpoint. -/
namespace BanajiYu.Signed.Tick.Stage
open Finset MeasureTheory ProbabilityTheory Markov Trace
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]
variable (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool) (p : ℕ) (hub : GSlot L)

abbrev C := classSet (groupStep Q L flip p) hub

def finish {n : ℕ} (h : GHistory L n) : C Q L flip p hub := toClass (groupStep Q L flip p) hub (last h)

def read {Z : Type*} (n : ℕ) (f : GHistory L n → Z) (z : C Q L flip p hub × GFuture R) : Z × GFuture R :=
  Prod.map f id (groupVisit L hp flip n (z.1.val,z.2))

def law {Z : Type*} [MeasurableSpace Z] (n : ℕ) (f : GHistory L n → Z) (s : C Q L flip p hub) :=
  (groupHistoryLaw Q L hp flip n s.val).map f

theorem measurable_read {Z : Type*} [MeasurableSpace Z] (n : ℕ) (f : GHistory L n → Z) :
    Measurable (read Q L hp flip p hub n f) :=
  ((measurable_of_finite f).prodMap measurable_id).comp ((measurable_group_visit L hp flip n).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))

instance law_probability {Z : Type*} [MeasurableSpace Z] (n : ℕ) (f : GHistory L n → Z) (s : C Q L flip p hub) :
    IsProbabilityMeasure (law Q L hp flip p hub n f s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite f).aemeasurable).mpr (group_history_probability Q L hp flip n s)

theorem read_law {Z : Type*} [MeasurableSpace Z] (n : ℕ) (f : GHistory L n → Z) (s : C Q L flip p hub) :
    (groupFuture Q).map (fun w => read Q L hp flip p hub n f (s,w)) =
      (law Q L hp flip p hub n f s).prod (groupFuture Q) := by
  let ν := groupHistoryLaw Q L hp flip n s.val
  let P := groupFuture Q
  have r : MeasurePreserving (fun w => groupVisit L hp flip n (s.val,w)) P (ν.prod P) :=
    ⟨(measurable_group_visit L hp flip n).comp (measurable_const.prodMk measurable_id),group_visit_law Q L hp flip n s.val⟩
  have post : MeasurePreserving f ν (ν.map f) := ⟨measurable_of_finite f,rfl⟩
  exact ((post.prod (MeasurePreserving.id P)).comp r).map_eq

theorem true_finish (hq : ∀ i r,0<Q i r) (m : ℕ) (s : C Q L flip p hub) (w : GFuture R) :
    let h := (groupVisit L hp flip (m*p) (s.val,w)).1
    (finish Q L flip p hub h).val = last h := by
  let K := groupStep Q L flip p
  let h := (groupVisit L hp flip (m*p) (s.val,w)).1
  have pos : 0 < groupStep Q L flip (m*p) s.val (last h) := prod_pos fun i _ =>
    visited_positive (Q i) (hq i) (L i) (hp i) (flip i) (m*p) (s.val i,w i)
  have hn (x y) : 0 ≤ K x y := prod_nonneg fun i _ => iterate_nonnegative _ (fun _ _ => measureReal_nonneg) _ (x i) (y i)
  have mem : last h ∈ classSet K hub := by
    by_contra miss
    have zero := outside_class_zero K hub hn s m (last h) miss
    change iterate (groupStep Q L flip p) m s.val (last h) = 0 at zero
    rw [group_step_power] at zero
    exact pos.ne' zero
  exact congrArg Subtype.val (class_identity K hub ⟨last h,mem⟩)

theorem buffer_atom (m : ℕ) (s t : C Q L flip p hub) :
    iterate (groupStep Q L flip p) m s.val t.val ≤
      (law Q L hp flip p hub (m*p) (finish Q L flip p hub) s).real {t} := by
  let K := groupStep Q L flip p
  let ν := groupHistoryLaw Q L hp flip (m*p) s.val
  let f := finish (n := m*p) Q L flip p hub
  rw [group_step_power,← group_visit_endpoint Q L hp flip]
  change ν.real (last ⁻¹' {t.val}) ≤ (ν.map f).real {t}
  simp only [Measure.real,Measure.map_apply (measurable_of_finite f) (measurableSet_singleton t)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  intro h hh
  change last h=t.val at hh
  change toClass K hub (last h)=t
  rw [hh,class_identity]

end
end BanajiYu.Signed.Tick.Stage

#print axioms BanajiYu.Signed.Tick.Stage.measurable_read
#print axioms BanajiYu.Signed.Tick.Stage.read_law
#print axioms BanajiYu.Signed.Tick.Stage.true_finish
#print axioms BanajiYu.Signed.Tick.Stage.buffer_atom
