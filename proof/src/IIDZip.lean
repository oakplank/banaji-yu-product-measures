import DigitPushforward

/-! Zipping two independent complete streams yields independent paired
letters, including nonidentical finite laws at different positions. -/
namespace BanajiYu.Prefix
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {I A B : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

def zipStreams (x : (I → A) × (I → B)) (i : I) := (x.1 i,x.2 i)

omit [Fintype A] [MeasurableSingletonClass A] [Fintype B] [MeasurableSingletonClass B] in
theorem measurable_zip : Measurable (zipStreams (I := I) (A := A) (B := B)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

theorem independent_zip (p : I → Measure A) [∀ i,IsProbabilityMeasure (p i)]
    (q : I → Measure B) [∀ i,IsProbabilityMeasure (q i)] :
    ((Measure.infinitePi p).prod (Measure.infinitePi q)).map zipStreams =
      Measure.infinitePi (fun i => (p i).prod (q i)) := by
  refine ((Measure.isProjectiveLimit_infinitePi _).unique ?_).symm
  intro F
  apply Measure.ext_of_singleton
  intro v
  let a := fun i : F => (v i).1
  let b := fun i : F => (v i).2
  have eqn : (F.restrict ∘ zipStreams) ⁻¹' {v} = ((F.restrict : (I → A) → (F → A)) ⁻¹' {a}) ×ˢ ((F.restrict : (I → B) → (F → B)) ⁻¹' {b}) := by
    ext x
    change (fun i : F => (x.1 i.val,x.2 i.val))=v ↔ (fun i : F => x.1 i.val)=a ∧ (fun i : F => x.2 i.val)=b
    constructor
    · intro h
      exact ⟨funext fun i => congrArg Prod.fst (congrFun h i),funext fun i => congrArg Prod.snd (congrFun h i)⟩
    · rintro ⟨h,g⟩
      exact funext fun i => Prod.ext (congrFun h i) (congrFun g i)
  rw [Measure.map_map (Finset.measurable_restrict F) measurable_zip,Measure.map_apply
    ((Finset.measurable_restrict F).comp measurable_zip) (measurableSet_singleton v),eqn,Measure.prod_prod,
    ← Measure.map_apply (Finset.measurable_restrict F) (measurableSet_singleton a),
    ← Measure.map_apply (Finset.measurable_restrict F) (measurableSet_singleton b),
    Measure.infinitePi_map_restrict,Measure.infinitePi_map_restrict]
  have atom (i : F) : ((p i.val).prod (q i.val)) {v i}=(p i.val) {(v i).1}*(q i.val) {(v i).2} := by
    rw [show ({v i} : Set (A × B))={(v i).1} ×ˢ {(v i).2} from Set.singleton_prod_singleton.symm,Measure.prod_prod]
  simp only [Measure.pi_singleton,atom,prod_mul_distrib,a,b]

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.independent_zip
