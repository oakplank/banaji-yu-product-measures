import DigitPushforward

/-! Independent tables can be sampled at disjoint indices and regrouped
into rows of different sizes. Empty rows are included. -/
namespace BanajiYu.Prefix
open MeasureTheory ProbabilityTheory
noncomputable section

theorem regroup_tables {I J : Type*} {A : I → Type*} {B : J → Type*}
    {X : (i : I) → A i → Type*} [∀ i a,MeasurableSpace (X i a)]
    {Y : (j : J) → B j → Type*} [∀ j b,MeasurableSpace (Y j b)]
    (μ : (i : I) → (a : A i) → Measure (X i a)) [∀ i a,IsProbabilityMeasure (μ i a)]
    (ν : (j : J) → (b : B j) → Measure (Y j b)) [∀ j b,IsProbabilityMeasure (ν j b)]
    (e : ((j : J) × B j) → (i : I) × A i) (inj : Function.Injective e)
    (g : (j : J) → (b : B j) → X (e ⟨j,b⟩).1 (e ⟨j,b⟩).2 → Y j b)
    (each : ∀ j b,MeasurePreserving (g j b) (μ (e ⟨j,b⟩).1 (e ⟨j,b⟩).2) (ν j b)) :
    MeasurePreserving (fun u j b => g j b (u (e ⟨j,b⟩).1 (e ⟨j,b⟩).2))
      (Measure.infinitePi fun i => Measure.infinitePi (μ i)) (Measure.infinitePi fun j => Measure.infinitePi (ν j)) := by
  let m := fun p : (i : I) × A i => μ p.1 p.2
  let n := fun p : (j : J) × B j => ν p.1 p.2
  let f := fun (u : (p : (i : I) × A i) → X p.1 p.2) (p : (j : J) × B j) => u (e p)
  let post := fun (u : (p : (j : J) × B j) → X (e p).1 (e p).2) (p : (j : J) × B j) => g p.1 p.2 (u p)
  have flat : MeasurePreserving (MeasurableEquiv.piCurry X).symm _ (Measure.infinitePi m) :=
    ⟨(MeasurableEquiv.piCurry X).symm.measurable,Measure.infinitePi_map_piCurry_symm μ⟩
  have select : MeasurePreserving f (Measure.infinitePi m) (Measure.infinitePi (fun p => m (e p))) :=
    ⟨Measurable.of_eval (fun p => measurable_pi_apply (e p)),Signed.Mask.product_subsequence m e inj⟩
  have applyEach : MeasurePreserving post (Measure.infinitePi (fun p => m (e p))) (Measure.infinitePi n) := by
    refine ⟨Measurable.of_eval (fun p => (each p.1 p.2).measurable.comp (measurable_pi_apply p)),?_⟩
    rw [show (Measure.infinitePi (fun p => m (e p))).map post=Measure.infinitePi (fun p => (m (e p)).map (g p.1 p.2)) from
      Measure.infinitePi_map_pi (fun p => m (e p)) (fun p => (each p.1 p.2).measurable)]
    exact congrArg Measure.infinitePi (funext fun p => (each p.1 p.2).map_eq)
  have collect : MeasurePreserving (MeasurableEquiv.piCurry Y) (Measure.infinitePi n) _ :=
    ⟨(MeasurableEquiv.piCurry Y).measurable,Measure.infinitePi_map_piCurry ν⟩
  exact collect.comp (applyEach.comp (select.comp flat))

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.regroup_tables
