import WordPair

/-! Two matched original words generate two independent original coordinates.
The probability of a matched good type and cell fits inside the original
close-pair probability, including for overlapping translated cylinders. -/
namespace BanajiYu.Signed.Threshold
open Finset MeasureTheory ProbabilityTheory Prefix Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem finite_match_mass {W K : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (p : PMF W) (f : W → K) (good : Finset W) :
    (p.toMeasure.prod p.toMeasure).real {z : W × W | z.1 ∈ good ∧ f z.1=f z.2} =
      ∑ w ∈ good,(p w).toReal*((p.map f) (f w)).toReal := by
  classical
  let E := {z : W × W | z.1 ∈ good ∧ f z.1=f z.2}
  have ms : MeasurableSet E := E.toFinite.measurableSet
  have val (w : W) : p.toMeasure (Prod.mk w ⁻¹' E) = if w ∈ good then (p.map f) (f w) else 0 := by
    by_cases hw : w ∈ good
    · rw [ite_eq_left hw,p.toMeasure_apply_fintype,PMF.map_apply,tsum_fintype]
      apply sum_congr rfl
      intro v _
      rw [indicator_apply]
      have iff : v ∈ Prod.mk w ⁻¹' E ↔ f w=f v := ⟨fun h => h.2,fun h => ⟨hw,h⟩⟩
      rw [iff]
    · have empty : Prod.mk w ⁻¹' E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hw h.1
      simp only [empty,measure_empty,ite_eq_right hw]
  change ((p.toMeasure.prod p.toMeasure) E).toReal = _
  rw [Measure.prod_apply ms,lintegral_fintype]
  simp_rw [val,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [ENNReal.toReal_sum (fun w _ => ENNReal.mul_ne_top (by split; exact (p.map f).apply_ne_top _; exact ENNReal.zero_ne_top) (p.apply_ne_top w))]
  simp only [ENNReal.toReal_mul,apply_ite ENNReal.toReal,ENNReal.toReal_zero,ite_mul,zero_mul,← sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact sum_congr rfl fun _ _ => mul_comm .. 

theorem original_matched_collision {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (S : System ι) (p : PMF ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (stat : μ = ∑ a,p a • μ.map (S.map a).eval) (n : ℕ) (B h : ℝ)
    (bounded : ∀ᵐ x ∂μ,|x|≤B) :
    (∑ w ∈ univ.filter (fun w : Word ι n => |(wordMap S w).scale| ≤ h),
      (iidWord p n w).toReal*(((iidWord p n).map (typeCell S)) (typeCell S w)).toReal) ≤
      (differenceLaw μ).real (Metric.ball 0 ((1+2*B)*h)) := by
  classical
  let q := iidWord p n
  let good := univ.filter fun w : Word ι n => |(wordMap S w).scale| ≤ h
  let E := {z : Word ι n × Word ι n | z.1 ∈ good ∧ typeCell S z.1 = typeCell S z.2}
  let ν := q.toMeasure.prod μ
  let X := fun z : Word ι n × ℝ => (wordMap S z.1).eval z.2
  have mX : Measurable X := ((measurable_of_countable (fun w : Word ι n => (wordMap S w).shift)).comp measurable_fst).add
    (((measurable_of_countable (fun w : Word ι n => (wordMap S w).scale)).comp measurable_fst).mul measurable_snd)
  have mp : MeasurePreserving X ν μ := ⟨mX,original_word_sample S p stat n⟩
  have first : MeasurePreserving Prod.fst ν q.toMeasure := measurePreserving_fst
  let r := (1+2*B)*h
  let D := (fun z : ℝ × ℝ => z.1-z.2) ⁻¹' Metric.ball 0 r
  have sub : (Prod.map Prod.fst Prod.fst ⁻¹' E) ≤ᵐ[ν.prod ν] (Prod.map X X ⁻¹' D) := by
    let probν : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
    have tail : MeasurePreserving Prod.snd ν μ := measurePreserving_snd
    have left : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
    have right : MeasurePreserving Prod.snd (ν.prod ν) ν := measurePreserving_snd
    have hb : ∀ᵐ z ∂ν,|z.2| ≤ B := tail.quasiMeasurePreserving.ae bounded
    filter_upwards [left.quasiMeasurePreserving.ae hb,right.quasiMeasurePreserving.ae hb] with z h1 h2 hz
    change X z.1-X z.2 ∈ Metric.ball 0 r
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact matched_outputs S hz.2 h1 h2 (mem_filter.mp hz.1).2
  rw [← finite_match_mass q (typeCell S) good]
  change ((q.toMeasure.prod q.toMeasure) E).toReal ≤ ((differenceLaw μ) (Metric.ball 0 r)).toReal
  have mD : MeasurableSet D := (measurable_fst.sub measurable_snd) measurableSet_ball
  have measurableDiff : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
  rw [differenceLaw,Measure.map_apply measurableDiff measurableSet_ball]
  change ((q.toMeasure.prod q.toMeasure) E).toReal ≤ ((μ.prod μ) D).toReal
  rw [← (first.prod first).measure_preimage E.toFinite.measurableSet.nullMeasurableSet,
    ← (mp.prod mp).measure_preimage mD.nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.finite_match_mass
#print axioms BanajiYu.Signed.Threshold.original_matched_collision
