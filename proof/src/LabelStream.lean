import TickTrace

/-! On the actual driving sequence, equal label marginals in every entrance
state give an iid stream. The next state may depend arbitrarily on the label. -/
namespace BanajiYu.Signed.Trace
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {S W Z : Type*} [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Z]

def output (emit : S × W → (Z × S) × W) : ℕ → S × W → Z
  | 0,x => (emit x).1.1
  | n+1,x => output emit n ((emit x).1.2,(emit x).2)

def labels (emit : S × W → (Z × S) × W) (x : S × W) (n : ℕ) := output emit n x

theorem measurable_labels (emit : S × W → (Z × S) × W) (m : Measurable emit) :
    Measurable (labels emit) := by
  apply Measurable.of_eval
  intro n
  induction n with
  | zero => exact measurable_fst.comp (measurable_fst.comp m)
  | succ n ih => exact ih.comp ((measurable_snd.comp (measurable_fst.comp m)).prodMk (measurable_snd.comp m))

omit [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Z] in
private lemma successive_box (emit : S × W → (Z × S) × W) (x : S × W) (E : ℕ → Set Z) (n : ℕ) :
    labels emit x ∈ Set.pi (range (n+1)) E ↔ (emit x).1.1 ∈ E 0 ∧
      labels emit ((emit x).1.2,(emit x).2) ∈ Set.pi (range n) (fun j => E (j+1)) := by
  constructor
  · intro h
    exact ⟨h 0 (mem_range.mpr (Nat.zero_lt_succ _)),fun j hj => h (j+1) (mem_range.mpr (by have := mem_range.mp hj; omega))⟩
  · rintro ⟨h,k⟩ j hj
    cases j with
    | zero => exact h
    | succ j => exact k j (mem_range.mpr (by have := mem_range.mp hj; omega))

theorem label_prefix (P : Measure W) [IsProbabilityMeasure P] (q : Measure Z)
    (emit : S × W → (Z × S) × W) (m : Measurable emit) (D : S → Measure (Z × S))
    (row : ∀ s,P.map (fun w => emit (s,w)) = (D s).prod P)
    (marginal : ∀ s,(D s).map Prod.fst = q) (n : ℕ) (s : S) (E : ℕ → Set Z)
    (hm : ∀ i,MeasurableSet (E i)) :
    P ((fun w => labels emit (s,w)) ⁻¹' Set.pi (range n) E) = ∏ i ∈ range n,q (E i) := by
  induction n generalizing s E with
  | zero => simp
  | succ n ih =>
    let B := Set.pi (range n) (fun j => E (j+1))
    let U : Set ((Z × S) × W) := {z | z.1.1 ∈ E 0 ∧ labels emit (z.1.2,z.2) ∈ B}
    have mB : MeasurableSet B := MeasurableSet.pi (range n).countable_toSet fun i _ => hm (i+1)
    have mU : MeasurableSet U := ((hm 0).preimage (measurable_fst.comp measurable_fst)).inter
      (mB.preimage ((measurable_labels emit m).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have same : (fun w => labels emit (s,w)) ⁻¹' Set.pi (range (n+1)) E = (fun w => emit (s,w)) ⁻¹' U := by
      ext w
      exact successive_box emit (s,w) E n
    let T := ∏ i ∈ range n,q (E (i+1))
    let F : Set (Z × S) := Prod.fst ⁻¹' E 0
    have hF : MeasurableSet F := (hm 0).preimage measurable_fst
    have piece (v : Z × S) : P (Prod.mk v ⁻¹' U) = F.indicator (fun _ => T) v := by
      classical
      by_cases hz : v.1 ∈ E 0
      · rw [Set.indicator_of_mem (show v ∈ F from hz)]
        have eqn : Prod.mk v ⁻¹' U = (fun w => labels emit (v.2,w)) ⁻¹' B := by ext w; simp [U,hz]
        rw [eqn]
        exact ih v.2 _ (fun i => hm (i+1))
      · have eqn : Prod.mk v ⁻¹' U = ∅ := by ext w; simp [U,hz]
        simp [eqn,F,Set.indicator,hz]
    have hmass : D s F = q (E 0) := by rw [← marginal s,Measure.map_apply measurable_fst (hm 0)]
    have me : Measurable (fun w => emit (s,w)) := m.comp (measurable_const.prodMk measurable_id)
    rw [same,← Measure.map_apply me mU,row,
      Measure.prod_apply mU]
    simp_rw [piece]
    rw [lintegral_indicator hF,lintegral_const,Measure.restrict_apply_univ,hmass,prod_range_succ']

theorem iid_label_stream (P : Measure W) [IsProbabilityMeasure P] (q : Measure Z) [IsProbabilityMeasure q]
    (emit : S × W → (Z × S) × W) (m : Measurable emit) (D : S → Measure (Z × S))
    (row : ∀ s,P.map (fun w => emit (s,w)) = (D s).prod P)
    (marginal : ∀ s,(D s).map Prod.fst = q) (s : S) :
    P.map (fun w => labels emit (s,w)) = Measure.infinitePi (fun _ : ℕ => q) := by
  classical
  apply Measure.eq_infinitePi
  intro I E hE
  let n := I.sup id+1
  have sub : I ⊆ range n := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  let F := fun j => if j ∈ I then E j else Set.univ
  have hF (j) : MeasurableSet (F j) := by by_cases hj : j ∈ I <;> simp [F,hj,hE]
  have box : Set.pi (↑I) E = Set.pi (range n) F := by
    ext v
    constructor
    · intro h j _
      by_cases hj : j ∈ I
      · rw [show F j = E j from ite_eq_left hj]
        exact h j hj
      · simp [F,hj]
    · intro h j hj
      change j ∈ I at hj
      have hmem : v j ∈ F j := h j (sub hj)
      rwa [show F j = E j from ite_eq_left hj] at hmem
  have ml : Measurable (fun w => labels emit (s,w)) := (measurable_labels emit m).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply ml
      (MeasurableSet.pi I.countable_toSet (fun j _ => hE j)),box,label_prefix P q emit m D row marginal n s F hF]
  calc
    _ = ∏ i ∈ I,q (F i) := (prod_subset sub (fun i _ hi => by simp [F,hi])).symm
    _ = _ := prod_congr rfl fun i hi => by simp [F,hi]

end
end BanajiYu.Signed.Trace

#print axioms BanajiYu.Signed.Trace.measurable_labels
#print axioms BanajiYu.Signed.Trace.label_prefix
#print axioms BanajiYu.Signed.Trace.iid_label_stream
