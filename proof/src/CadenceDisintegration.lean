import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Disintegrating an invariant probability over an exactly invariant
measurable parameter gives stationary measures on its actual fibers. -/
namespace BanajiYu.Signed.Cadence
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] {P : Measure X} [IsProbabilityMeasure P] {ψ : X → Y}

def fiberLaw (P : Measure X) [IsProbabilityMeasure P] (ψ : X → Y) : Kernel Y X := condDistrib id ψ P

instance : IsMarkovKernel (fiberLaw P ψ) := by unfold fiberLaw; infer_instance

theorem fiber_mixture (hψ : Measurable ψ) : (fiberLaw P ψ) ∘ₘ P.map ψ=P := by
  simpa [fiberLaw] using condDistrib_comp_map hψ.aemeasurable (aemeasurable_id (μ := P))

theorem fiber_ae (hψ : Measurable ψ) {p : X → Prop} (h : ∀ᵐ x ∂P,p x) :
    ∀ᵐ y ∂P.map ψ,∀ᵐ x ∂fiberLaw P ψ y,p x := by
  apply Measure.ae_ae_of_ae_comp
  rwa [fiber_mixture hψ]

theorem on_fiber [MeasurableEq Y] (hψ : Measurable ψ) :
    ∀ᵐ y ∂P.map ψ,∀ᵐ x ∂fiberLaw P ψ y,ψ x=y := by
  apply Measure.ae_ae_of_ae_compProd (p := fun z : Y × X => ψ z.2=z.1)
  rw [fiberLaw,compProd_map_condDistrib hψ.aemeasurable aemeasurable_id]
  exact (ae_map_iff (hψ.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hψ.comp measurable_snd) measurable_fst)).mpr (Eventually.of_forall fun _ => rfl)

theorem fiber_preserving {T : X → X} (mp : MeasurePreserving T P P) (hψ : Measurable ψ)
    (fixed : ψ ∘ T=ψ) : ∀ᵐ y ∂P.map ψ,MeasurePreserving T (fiberLaw P ψ y) (fiberLaw P ψ y) := by
  let pair := fun x : X => (ψ x,x)
  have mpair : Measurable pair := hψ.prodMk measurable_id
  have same : (fun x => (ψ x,T x))=pair ∘ T := by
    funext x
    exact Prod.ext (congrFun fixed x).symm rfl
  have joint : P.map (fun x => (ψ x,T x))=P.map pair := by
    rw [same,← Measure.map_map mpair mp.measurable,mp.map_eq]
  have eqn : condDistrib T ψ P=condDistrib id ψ P := by
    rw [condDistrib,condDistrib]
    congr 1
  have h := condDistrib_comp hψ.aemeasurable (aemeasurable_id (μ := P)) mp.measurable
  filter_upwards [h] with y hy
  refine ⟨mp.measurable,?_⟩
  change ((condDistrib id ψ P) y).map T=(condDistrib id ψ P) y
  rw [← Kernel.map_apply _ mp.measurable,← hy,Function.comp_id,eqn]

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.fiber_mixture
#print axioms BanajiYu.Signed.Cadence.on_fiber
#print axioms BanajiYu.Signed.Cadence.fiber_preserving
