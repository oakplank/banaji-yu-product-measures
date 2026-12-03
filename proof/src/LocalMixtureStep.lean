import LocalBoxMixtures

/-! Combine the selected good tangent bounds, the full bad-prefix mass,
and the error in changing the localization box at the two radii. -/
namespace BanajiYu.Signed.Bands
open Set Finset MeasureTheory ProbabilityTheory Continue45
open scoped ENNReal BigOperators Convolution
noncomputable section
variable {J Ω : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace Ω]

omit [Fintype J] in
theorem finite_singletons_real (p : Measure J) [IsFiniteMeasure p] (S : Finset J) :
    (∑ i∈S,p.real {i})=p.real (S : Set J) := by
  simpa only [preimage_id_eq,id_eq] using (sum_measureReal_preimage_singleton (μ := p) S (f := id)
    (fun j _ => measurable_id (measurableSet_singleton j)))

theorem local_mixture_step (p : Measure J) [IsProbabilityMeasure p] (q : Measure Ω) [IsProbabilityMeasure q]
    (A : Set (J × Ω)) (selected bad : Finset J) (f : J × Ω → ℝ) (mf : Measurable f)
    {r gain δ : ℝ} (rp : 0<r) (gp : 0≤gain) (dp : 0≤δ)
    (boundary : (p.prod q) {z | ¬(z∈A ↔ z.1∈selected)}≤ENNReal.ofReal δ)
    (good : ∀ i∈selected,i∉bad → ∀ E,MeasurableSet E →
      let η := q.map (fun z => f (i,z))
      (η ∗ centeredBox (r/2)).real E≤(η ∗ centeredBox r).real E+gain)
    {E : Set ℝ} (mE : MeasurableSet E) :
    let μ := ((p.prod q).restrict A).map f
    (μ ∗ centeredBox (r/2)).real E≤(μ ∗ centeredBox r).real E+(gain+p.real (bad : Set J)+2*δ) := by
  classical
  let S := (selected : Set J)
  let Q := p.prod q
  let B := S ×ˢ (Set.univ : Set Ω)
  let η := fun i => q.map (fun z => f (i,z))
  have m (i : J) : Measurable (fun z => f (i,z)) := mf.comp measurable_prodMk_left
  have pr (i : J) : IsProbabilityMeasure (η i) := (Measure.isProbabilityMeasure_map_iff (m i).aemeasurable).mpr inferInstance
  let first := centeredBox_probability rp
  let second := centeredBox_probability (half_pos rp)
  have bd : Q {z | ¬(z∈A ↔ z∈B)}≤ENNReal.ofReal δ := by simpa only [B,S,Q,Set.mem_prod,Set.mem_univ,and_true,Finset.mem_coe] using boundary
  have db : Q {z | ¬(z∈B ↔ z∈A)}≤ENNReal.ofReal δ := by simpa only [iff_comm (a := _∈B)] using bd
  have less := masked_smoothing_le Q f mf (centeredBox (r/2)) A B dp bd mE
  have more := masked_smoothing_le Q f mf (centeredBox r) B A dp db mE
  let x := fun i => (η i ∗ centeredBox (r/2)).real E
  let y := fun i => (η i ∗ centeredBox r).real E
  let w := fun i => p.real {i}
  let v := fun i => (p.restrict S).real {i}
  have weight (i : J) : v i=if i∈selected then w i else 0 := by
    change (p.restrict S).real {i}=_
    rw [measureReal_restrict_apply (measurableSet_singleton i)]
    by_cases h : i∈selected
    · rw [ite_eq_left h,Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)]
    · rw [ite_eq_right h,Set.disjoint_singleton_left.mpr h |>.inter_eq,measureReal_empty]
  have one (i : J) : v i*x i≤v i*y i+w i*gain+(if i∈bad then w i else 0) := by
    have hn : 0≤w i := measureReal_nonneg
    have yn : 0≤y i := measureReal_nonneg
    have c := mul_nonneg hn gp
    have yn' := mul_nonneg hn yn
    rw [weight]
    by_cases inside : i∈selected
    · rw [ite_eq_left inside]
      by_cases b : i∈bad
      · rw [ite_eq_left b]
        have bound : x i≤1 := by
          change (η i ∗ centeredBox (r/2)).real E≤1
          simp
        linarith [mul_le_mul_of_nonneg_left bound hn]
      · rw [ite_eq_right b,add_zero,← mul_add]
        exact mul_le_mul_of_nonneg_left (good i inside b E mE) hn
    · rw [ite_eq_right inside,zero_mul,zero_mul,zero_add]
      split <;> linarith
  have total : ∑ i,w i=1 := by simpa [measureReal_def,w] using finite_singletons_real p univ
  have badMass : (∑ i,if i∈bad then w i else 0)=p.real (bad : Set J) := by
    rw [← Finset.sum_filter]; simp only [filter_mem_eq_inter,Finset.univ_inter]
    exact finite_singletons_real p bad
  have sum := sum_le_sum (s := univ) (fun i _ => one i)
  simp only [sum_add_distrib,← sum_mul,total,one_mul,badMass] at sum
  have small := selected_prefix_sum p q S f mf (centeredBox (r/2)) mE
  have large := selected_prefix_sum p q S f mf (centeredBox r) mE
  change ((Q.restrict B).map f ∗ centeredBox (r/2)).real E=∑ i,v i*x i at small
  change ((Q.restrict B).map f ∗ centeredBox r).real E=∑ i,v i*y i at large
  change ((Q.restrict A).map f ∗ centeredBox (r/2)).real E≤((Q.restrict A).map f ∗ centeredBox r).real E+_
  linarith only [less,more,small,large,sum]
end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.finite_singletons_real
#print axioms BanajiYu.Signed.Bands.local_mixture_step
