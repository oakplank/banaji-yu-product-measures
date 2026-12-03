import IndependentInputMixture

/-! Pair independently sampled finite coordinate families. The private
alphabet can have a different type in every coordinate. -/
namespace BanajiYu.Prefix
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I]
variable {A B : I → Type*} [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSpace (B i)]

theorem pair_families (p : (i : I) → Measure (A i)) (q : (i : I) → Measure (B i))
    [∀ i,IsProbabilityMeasure (p i)] [∀ i,IsProbabilityMeasure (q i)] :
    MeasurePreserving (fun z : ((i : I) → A i) × ((i : I) → B i) => fun i => (z.1 i,z.2 i))
      ((Measure.pi p).prod (Measure.pi q)) (Measure.pi (fun i => (p i).prod (q i))) := by
  let F := fun (z : ((i : I) → A i) × ((i : I) → B i)) i => (z.1 i,z.2 i)
  have mf : Measurable F := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨mf,Eq.symm (Measure.pi_eq ?_)⟩
  intro D md
  have mD := MeasurableSet.univ_pi md
  rw [Measure.map_apply mf mD,Measure.prod_apply (mf mD)]
  let f := fun (i : I) (a : A i) => q i (Prod.mk a ⁻¹' D i)
  have m (i) : Measurable (f i) := measurable_measure_prodMk_left (md i)
  have row (x : (i : I) → A i) : (Measure.pi q) (Prod.mk x ⁻¹' (F ⁻¹' Set.univ.pi D))=∏ i,f i (x i) := by
    change (Measure.pi q) (Set.univ.pi (fun i => Prod.mk (x i) ⁻¹' D i))=_
    exact Measure.pi_pi _ _
  simp_rw [row]
  have ind : iIndepFun (fun i (x : (i : I) → A i) => f i (x i)) (Measure.pi p) := by
    rw [← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (fun i => m i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ ind (fun i => (m i).comp (measurable_pi_apply i))]
  apply prod_congr rfl
  intro i _
  rw [Measure.prod_apply (md i)]
  have ev := (measurePreserving_eval p i).map_eq
  conv_rhs => rw [← ev,lintegral_map (m i) (measurable_pi_apply i)]

theorem apply_family (p : (i : I) → Measure (A i)) (q : (i : I) → Measure (B i))
    [∀ i,IsProbabilityMeasure (p i)] (f : (i : I) → A i → B i) (h : ∀ i,MeasurePreserving (f i) (p i) (q i)) :
    MeasurePreserving (fun x i => f i (x i)) (Measure.pi p) (Measure.pi q) := by
  refine ⟨Measurable.of_eval (fun i => (h i).measurable.comp (measurable_pi_apply i)),?_⟩
  rw [Measure.pi_map_pi (fun i => (h i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (h i).map_eq)
end
end BanajiYu.Prefix
#print axioms BanajiYu.Prefix.pair_families
#print axioms BanajiYu.Prefix.apply_family
