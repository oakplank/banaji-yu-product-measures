import JointTrace
import MarkTable

/-! Join independent auxiliary tables to an original path. The infinite
label stream is iid and every retained label equals the actual payload at
that time on the same unmodified trajectory. -/
namespace BanajiYu.Signed.Mark
open Finset MeasureTheory ProbabilityTheory Trace Tick
open scoped ENNReal BigOperators
noncomputable section
variable {S Y W : Type*} [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace W]
    [MeasurableSpace (Option Y)] [MeasurableSingletonClass (Option Y)]

abbrev Seeds (S Y : Type*) := ℕ → Table S Y

def emit (raw : S × W → (Y × S) × W) (z : S × (W × Seeds S Y)) : (Option Y × S) × (W × Seeds S Y) :=
  let r := raw (z.1,z.2.1)
  (mark z.1 (r.1,z.2.2 0),(r.2,fun j => z.2.2 (j+1)))

omit [MeasurableSingletonClass (Option Y)] in
theorem measurable_emit (raw : S × W → (Y × S) × W) (mr : Measurable raw) : Measurable (emit raw) := by
  classical
  have r : Measurable (fun z : S × (W × Seeds S Y) => raw (z.1,z.2.1)) := mr.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have u : Measurable (fun z : S × (W × Seeds S Y) => z.2.2) := measurable_snd.comp measurable_snd
  let f := fun z : S × ((Y × S) × Table S Y) => mark z.1 z.2
  have t := (measurable_of_finite f).comp (measurable_fst.prodMk
    ((measurable_fst.comp r).prodMk ((measurable_pi_apply 0).comp u)))
  exact t.prodMk ((measurable_snd.comp r).prodMk (Measurable.of_eval fun j => (measurable_pi_apply (j+1)).comp u))

omit [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y]
     [MeasurableSingletonClass Y] [MeasurableSpace W] [MeasurableSpace (Option Y)] [MeasurableSingletonClass (Option Y)] in
theorem kept_is_original (raw : S × W → (Y × S) × W) (n : ℕ) (z : S × (W × Seeds S Y)) :
    labels (emit raw) z n = none ∨ labels (emit raw) z n = some (labels raw (z.1,z.2.1) n) := by
  induction n generalizing z with
  | zero =>
    cases hh : z.2.2 0 (z.1,(raw (z.1,z.2.1)).1.1) <;> simp [labels,output,emit,mark,hh]
  | succ n ih =>
    exact ih ((emit raw z).1.2,(emit raw z).2)

theorem original_iid_marks (P : Measure W) [IsProbabilityMeasure P] (raw : S × W → (Y × S) × W) (mr : Measurable raw)
    (D : S → Measure (Y × S)) [∀ s,IsProbabilityMeasure (D s)]
    (one : ∀ s,P.map (fun w => raw (s,w)) = (D s).prod P)
    (π : PMF Y) (a : ℝ≥0∞) (ha : a ≤ 1) (minor : ∀ s y,a*π y ≤ payload D s y) (s : S) :
    let U := tables (chance D π a) (chance_le D π a minor)
    (P.prod (future U)).map (fun w => labels (emit raw) (s,w)) = future (tagLaw π a ha) := by
  classical
  let U := tables (chance D π a) (chance_le D π a minor)
  let V := future U
  let K := fun s => (((D s).prod U.toMeasure).map (mark s))
  have rows (x : S) : (P.prod V).map (fun w => emit raw (x,w)) = (K x).prod (P.prod V) := by
    have r : MeasurePreserving (fun w => raw (x,w)) P ((D x).prod P) :=
      ⟨mr.comp (measurable_const.prodMk measurable_id),one x⟩
    have m : MeasurePreserving (mark x) ((D x).prod U.toMeasure) (K x) := ⟨measurable_of_finite _,rfl⟩
    exact ((m.prod (MeasurePreserving.id (P.prod V))).comp
      ((regroup (D x) P U.toMeasure V).comp (r.prod (split_preserving U)))).map_eq
  exact iid_label_stream (P.prod V) _ (emit raw) (measurable_emit raw mr) K rows (tagged_row D π a ha minor) s

end
end BanajiYu.Signed.Mark

#print axioms BanajiYu.Signed.Mark.measurable_emit
#print axioms BanajiYu.Signed.Mark.kept_is_original
#print axioms BanajiYu.Signed.Mark.original_iid_marks
