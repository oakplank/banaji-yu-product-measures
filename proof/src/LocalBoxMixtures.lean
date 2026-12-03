import PhysicalBoxTools
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Change the input box to its private prefix approximation, then
average the true conditional output laws over the selected prefixes. -/
namespace BanajiYu.Signed.Bands
open Set Finset MeasureTheory ProbabilityTheory Continue45
open scoped ENNReal BigOperators Convolution
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem masked_smoothing_le (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ) (mf : Measurable f)
    (κ : Measure ℝ) [IsProbabilityMeasure κ] (A B : Set Ω) {δ : ℝ} (dp : 0≤δ)
    (err : P {z | ¬(z∈A ↔ z∈B)}≤ENNReal.ofReal δ) {E : Set ℝ} (mE : MeasurableSet E) :
    ((P.restrict A).map f ∗ κ).real E ≤ ((P.restrict B).map f ∗ κ).real E+δ := by
  let D := {z | ¬(z∈A ↔ z∈B)}
  let g := fun z => κ ((f z+·) ⁻¹' E)
  have sub : A⊆B∪D := by
    intro z hz
    by_cases hb : z∈B
    · exact Or.inl hb
    · exact Or.inr (fun h => hb (h.mp hz))
  have lost : (∫⁻ z in D,g z ∂P)≤ENNReal.ofReal δ := by
    calc
      _ ≤ ∫⁻ _z in D,(1:ℝ≥0∞) ∂P := lintegral_mono (fun z => prob_le_one)
      _ = P D := by simp
      _ ≤ _ := err
  have h := (lintegral_mono_set (μ := P) (f := g) sub).trans ((lintegral_union_le g B D).trans (add_le_add le_rfl lost))
  have fin : (∫⁻ z in B,g z ∂P)≠∞ := by
    exact ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) (fun z => prob_le_one))
  rw [measureReal_def,measureReal_def,map_convolution_apply _ _ f mf mE,map_convolution_apply _ _ f mf mE]
  simpa only [ENNReal.toReal_add fin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal dp] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.ofReal_ne_top⟩) h

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
theorem smoothed_prefix_sum (p : Measure J) [IsFiniteMeasure p] (q : Measure Ω) [IsProbabilityMeasure q]
    (f : J × Ω → ℝ) (mf : Measurable f) (κ : Measure ℝ) [IsProbabilityMeasure κ] {E : Set ℝ} (mE : MeasurableSet E) :
    ((p.prod q).map f ∗ κ).real E=∑ i,p.real {i}*((q.map (fun z => f (i,z))) ∗ κ).real E := by
  let g := fun z : J × Ω => κ ((f z+·) ⁻¹' E)
  have mg : Measurable g := measurable_measure_prodMk_left
    (show MeasurableSet ((fun z : (J × Ω) × ℝ => f z.1+z.2) ⁻¹' E) from ((mf.comp measurable_fst).add measurable_snd) mE)
  have m (i : J) : Measurable (fun z => f (i,z)) := mf.comp measurable_prodMk_left
  let ν := fun i => q.map (fun z => f (i,z)) ∗ κ
  have per (i : J) : (∫⁻ z,g (i,z) ∂q)=ν i E := (map_convolution_apply q κ _ (m i) mE).symm
  rw [measureReal_def,map_convolution_apply (p.prod q) κ f mf mE]
  change (∫⁻ z,g z ∂p.prod q).toReal=_
  rw [lintegral_prod _ mg.aemeasurable,lintegral_fintype]
  simp only [per]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  apply sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul,mul_comm]
  rfl

theorem selected_prefix_sum (p : Measure J) [IsProbabilityMeasure p] (q : Measure Ω) [IsProbabilityMeasure q]
    (S : Set J) (f : J × Ω → ℝ) (mf : Measurable f) (κ : Measure ℝ) [IsProbabilityMeasure κ] {E : Set ℝ} (mE : MeasurableSet E) :
    (((p.prod q).restrict (S ×ˢ Set.univ)).map f ∗ κ).real E=∑ i,(p.restrict S).real {i}*((q.map (fun z => f (i,z))) ∗ κ).real E := by
  rw [← Measure.restrict_prod_eq_prod_univ]
  exact smoothed_prefix_sum _ q f mf κ mE
end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.masked_smoothing_le
#print axioms BanajiYu.Signed.Bands.selected_prefix_sum

