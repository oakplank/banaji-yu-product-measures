import RealOrbit
import ShiftTailGain
import UnitLaw

/-! The iid word shift preserves the fresh source and its fair orientation.
The sign change may depend on the word that has just retired. -/
namespace BanajiYu.Signed.RealClock
open Set MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal
noncomputable section

theorem skew_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure X)
    (ν : Measure Y) [SFinite ν] (T : X → X) (base : MeasurePreserving T ρ ρ)
    (g : X × Y → Y) (mg : Measurable g) (fiber : ∀ x,MeasurePreserving (fun y => g (x,y)) ν ν) :
    MeasurePreserving (fun z : X × Y => (T z.1,g z)) (ρ.prod ν) (ρ.prod ν) := by
  let H := fun z : X × Y => (T z.1,g z)
  have mh : Measurable H := (base.measurable.comp measurable_fst).prodMk mg
  refine ⟨mh,?_⟩
  ext E mE
  change (ρ.prod ν).map H E=_
  rw [Measure.map_apply mh mE,Measure.prod_apply (mh mE),Measure.prod_apply mE]
  let f := fun x => ν (Prod.mk x ⁻¹' E)
  have mf : Measurable f := measurable_measure_prodMk_left mE
  apply Eq.trans _ (base.lintegral_comp mf)
  apply lintegral_congr
  intro x
  change ν ((fun y => g (x,y)) ⁻¹' (Prod.mk (T x) ⁻¹' E))=_
  exact (fiber x).measure_preimage (mE.preimage measurable_prodMk_left).nullMeasurableSet

def fair := (PMF.uniformOfFintype Bool).toMeasure
instance : IsProbabilityMeasure fair := PMF.toMeasure.isProbabilityMeasure _

theorem flip_preserving : MeasurePreserving Bool.not fair fair := by
  let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  refine ⟨measurable_of_finite _,?_⟩
  change (PMF.uniformOfFintype Bool).toMeasure.map e=(PMF.uniformOfFintype Bool).toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _),Tick.Letters.uniform_equiv]

variable {ι : Type*} [Fintype ι] (S : System ι) {n : ℕ}
def freshBase (q : PMF (Rule ι n)) : Measure (Marked ι n) := (digitMeasure (fun _ : ℕ => q)).prod fair
instance (q : PMF (Rule ι n)) : IsProbabilityMeasure (freshBase q) := by unfold freshBase; infer_instance

theorem signed_renew_preserving (q : PMF (Rule ι n)) : MeasurePreserving (renew S) (freshBase q) (freshBase q) := by
  let T := Components.ruleShift (R := Rule ι n) 1
  let g := fun z : Marked ι n => if slope S (z.1 0)<0 then !z.2 else z.2
  have ms : Measurable fun z : Marked ι n => slope S (z.1 0) :=
    (measurable_of_finite (slope S (n := n))).comp ((measurable_pi_apply 0).comp measurable_fst)
  have mg : Measurable g := ((measurable_of_finite Bool.not).comp measurable_snd).ite
    (measurableSet_lt ms measurable_const) measurable_snd
  apply skew_preserving _ fair T (Components.rule_shift_preserving q 1) g mg
  intro x
  by_cases h : slope S (x 0)<0
  · simpa only [g,ite_eq_left h] using flip_preserving
  · have eqn : (fun y => g (x,y))=id := by funext y; simp [g,h]
    rw [eqn]
    exact MeasurePreserving.id fair

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.flip_preserving
#print axioms BanajiYu.Signed.RealClock.signed_renew_preserving
