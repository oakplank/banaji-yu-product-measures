import TickTrace

/-! Independent physical clocks use different rule alphabets. Grouping their
observed paths separates the entire unused future in all coordinates at once. -/
namespace BanajiYu.Signed.Trace
open Finset MeasureTheory ProbabilityTheory MeasurableSpace Tick
open scoped ENNReal BigOperators
noncomputable section

variable {I : Type*} [Fintype I] {A B : I → Type*} [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSpace (B i)]

def collect (z : (i : I) → A i × B i) := (fun i => (z i).1,fun i => (z i).2)

theorem collect_preserving (μ : ∀ i,Measure (A i)) (ν : ∀ i,Measure (B i)) [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)] :
    MeasurePreserving (collect (A := A) (B := B)) (Measure.pi fun i => (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
  have mc : Measurable (collect (A := A) (B := B)) :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  refine ⟨mc,?_⟩
  refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
     (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_).symm
  · exact (generateFrom_eq_prod generateFrom_pi generateFrom_pi
      (Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).isCountablySpanning
      (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn).isCountablySpanning).symm
  · rintro _ ⟨_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩
    have h := (MeasurableSet.univ_pi (Set.mem_univ_pi.mp hs)).prod (MeasurableSet.univ_pi (Set.mem_univ_pi.mp ht))
    rw [Measure.map_apply mc h]
    rw [show collect ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) = Set.univ.pi (fun i => s i ×ˢ t i) by
      ext x; simp [collect,Set.mem_pi,forall_and]]
    simp only [Measure.prod_prod,Measure.pi_pi,prod_mul_distrib]

theorem regroup {X Y Z V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (η : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] :
    MeasurePreserving (fun z : (X × Y) × (Z × V) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (ρ.prod η)) ((μ.prod ρ).prod (ν.prod η)) := by
  let f := fun z : (X × Y) × (Z × V) => ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have mf : Measurable f := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine ⟨mf,?_⟩
  refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_prod.prod isPiSystem_prod)
    ((μ.toFiniteSpanningSetsIn.prod ρ.toFiniteSpanningSetsIn).prod
     (ν.toFiniteSpanningSetsIn.prod η.toFiniteSpanningSetsIn)) ?_).symm
  · exact (generateFrom_eq_prod generateFrom_prod generateFrom_prod
      (μ.toFiniteSpanningSetsIn.prod ρ.toFiniteSpanningSetsIn).isCountablySpanning
      (ν.toFiniteSpanningSetsIn.prod η.toFiniteSpanningSetsIn).isCountablySpanning).symm
  · rintro _ ⟨_,⟨a,ma,c,mc,rfl⟩,_,⟨b,mb,d,md,rfl⟩,rfl⟩
    have m := (ma.prod mc).prod (mb.prod md)
    rw [Measure.map_apply mf m]
    rw [show f ⁻¹' ((a ×ˢ c) ×ˢ (b ×ˢ d)) = ((a ×ˢ b) ×ˢ (c ×ˢ d)) by ext; simp [f,and_and_and_comm]]
    simp only [Measure.prod_prod]
    ac_rfl

theorem group_clock_trace {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]
    (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (flip : ∀ i,R i → Bool) (n : ℕ) (s : ∀ i,State (R i)) :
    (Measure.pi fun i => future (Q i)).map
      (fun w => collect (fun i => visit (advance (L i) (flip i)) n (s i,w i))) =
    (Measure.pi fun i => historyLaw (step (Q i) (L i) (flip i)) n (s i)).prod (Measure.pi fun i => future (Q i)) := by
  let P := fun i => future (Q i)
  let D := fun i => historyLaw (step (Q i) (L i) (flip i)) n (s i)
  let inst (i : I) : IsProbabilityMeasure (D i) := history_probability _ (step_prob _ _ _) n (s i)
  have one (i : I) : MeasurePreserving (fun w => visit (advance (L i) (flip i)) n (s i,w)) (P i) ((D i).prod (P i)) :=
    ⟨(measurable_visit _ (measurable_advance _ _) n).comp (measurable_const.prodMk measurable_id),signed_clock_trace _ _ _ _ _⟩
  exact ((collect_preserving D P).comp (measurePreserving_pi P _ one)).map_eq

end
end BanajiYu.Signed.Trace

#print axioms BanajiYu.Signed.Trace.collect_preserving
#print axioms BanajiYu.Signed.Trace.regroup
#print axioms BanajiYu.Signed.Trace.group_clock_trace
