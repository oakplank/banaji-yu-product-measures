import BoxSpatial


/-! Couple the nonlinear map and its tangent on the same probability
space. A uniform box of radius r has width 2r. -/

open Set MeasureTheory
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

private theorem interval_piece (B : Set ℝ) {x y r : ℝ} (h : x ≤ y) :
    volume (B ∩ Ioc x (x+r)) ≤ volume (B ∩ Ioc y (y+r)) + ENNReal.ofReal (y-x) := by
  calc
    _ ≤ volume ((B ∩ Ioc y (y+r)) ∪ Ioc x y) := by
      apply measure_mono
      rintro t ⟨hB,hl,hr⟩
      by_cases ht : t ≤ y
      · exact Or.inr ⟨hl,ht⟩
      · exact Or.inl ⟨hB,lt_of_not_ge ht,hr.trans (add_le_add h (le_refl r))⟩
    _ ≤ _ := by simpa only [Real.volume_Ioc] using
                  measure_union_le (μ := volume) (B ∩ Ioc y (y+r)) (Ioc x y)

/-- Moving a uniform output kernel by e changes its mass on any test set by
at most |e| divided by its width. The bound holds at arbitrary displacements. -/
theorem box_kernel_shift (B : Set ℝ) (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (B ∩ Ioc x (x+r)) / ENNReal.ofReal r ≤
      volume (B ∩ Ioc y (y+r)) / ENNReal.ofReal r + ENNReal.ofReal (|x-y|/r) := by
  have raw : volume (B ∩ Ioc x (x+r)) ≤ volume (B ∩ Ioc y (y+r)) + ENNReal.ofReal |x-y| := by
    rcases le_total x y with h|h
    · simpa only [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using interval_piece B (r := r) h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      calc
        _ ≤ volume ((B ∩ Ioc y (y+r)) ∪ Ioc (y+r) (x+r)) := by
          apply measure_mono
          rintro t ⟨hB,hl,hr'⟩
          by_cases ht : t ≤ y+r
          · exact Or.inl ⟨hB,h.trans_lt hl,ht⟩
          · exact Or.inr ⟨lt_of_not_ge ht,hr'⟩
        _ ≤ _ := by simpa only [Real.volume_Ioc,add_sub_add_right_eq_sub] using
                     measure_union_le (μ := volume) (B ∩ Ioc y (y+r)) (Ioc (y+r) (x+r))
  rw [ENNReal.ofReal_div_of_pos hr]
  simpa only [div_eq_mul_inv,add_mul] using
    mul_le_mul' raw (le_refl (ENNReal.ofReal r)⁻¹)


theorem centeredBox_scale {g r : ℝ} (g0 : 0 < g) (r0 : 0 < r) :
    (centeredBox r).map (g*·)=centeredBox (g*r) := by
  let := centeredBox_probability r0
  let := centeredBox_probability (mul_pos g0 r0)
  let : IsProbabilityMeasure ((centeredBox r).map (g*·)) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_mul,charFun_centeredBox r0,charFun_centeredBox (mul_pos g0 r0)]
  rw [show r*(g*t)=g*r*t by ring]

theorem affine_box_rescale (μ : Measure ℝ) [IsProbabilityMeasure μ] {g r : ℝ}
    (g0 : 0 < g) (r0 : 0 < r) (a : ℝ) :
    μ.map (fun x => g*x+a) ∗ centeredBox (g*r) =
      (μ ∗ centeredBox r).map (fun x => g*x+a) := by
  let := centeredBox_probability r0
  have hm : Measurable (fun x : ℝ => g*x+a) := by fun_prop
  have km : Measurable (g*·) := by fun_prop
  rw [← centeredBox_scale g0 r0]
  unfold Measure.conv
  rw [Measure.map_prod_map _ _ hm km,Measure.map_map measurable_add (hm.prodMap km),Measure.map_map hm measurable_add]
  congr 1
  funext z
  dsimp
  ring

theorem centeredBox_translate {r : ℝ} (r0 : 0 < r) (x : ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    centeredBox r ((x+·) ⁻¹' S)=volume (S ∩ Ioc (x-r) (x+r))/ENNReal.ofReal (2*r) := by
  have pre : (x+·) ⁻¹' (S ∩ Ioc (x-r) (x+r))=((x+·) ⁻¹' S) ∩ Ioc (-r) r := by
    ext y
    change (x+y ∈ S ∧ x-r < x+y ∧ x+y ≤ x+r) ↔ x+y ∈ S ∧ -r < y ∧ y ≤ r
    constructor <;> rintro ⟨inS,lo,hi⟩ <;> exact ⟨inS,by linarith,by linarith⟩
  have m : Measurable (fun y : ℝ => x+y) := by fun_prop
  rw [centeredBox,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (m hs),
    ← pre,measure_preimage_add,one_div,ENNReal.ofReal_inv_of_pos (by positivity),div_eq_mul_inv,mul_comm]

theorem map_convolution_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (κ : Measure ℝ) [IsFiniteMeasure κ] (f : Ω → ℝ)
    (mf : Measurable f) {S : Set ℝ} (hs : MeasurableSet S) :
    (P.map f ∗ κ) S=∫⁻ x,κ ((f x+·) ⁻¹' S) ∂P := by
  have eq : (P.map f).prod κ=(P.prod κ).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map P κ mf measurable_id
  rw [Measure.conv,eq,Measure.map_map measurable_add (mf.prodMap measurable_id),
    Measure.map_apply (measurable_add.comp (mf.prodMap measurable_id)) hs,
    Measure.prod_apply ((measurable_add.comp (mf.prodMap measurable_id)) hs)]
  rfl

theorem coupled_box_mass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → ℝ) (mf : Measurable f) (mg : Measurable g) {r E : ℝ}
    (r0 : 0 < r) (E0 : 0 ≤ E) (close : ∀ᵐ x ∂P, |f x-g x| ≤ E)
    {S : Set ℝ} (hs : MeasurableSet S) :
    |(P.map f ∗ centeredBox r).real S-(P.map g ∗ centeredBox r).real S| ≤ E/(2*r) := by
  let := centeredBox_probability r0
  have width : 0 < 2*r := by positivity
  have dir (u v : Ω → ℝ) (mu : Measurable u) (mv : Measurable v) (good : ∀ᵐ x ∂P,|u x-v x| ≤ E) :
      (P.map u ∗ centeredBox r).real S ≤ (P.map v ∗ centeredBox r).real S+E/(2*r) := by
    let : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).mpr inferInstance
    have pr : (P.map u ∗ centeredBox r) S ≤ (P.map v ∗ centeredBox r) S+ENNReal.ofReal (E/(2*r)) := by
      rw [map_convolution_apply P _ u mu hs,map_convolution_apply P _ v mv hs]
      calc
        _ ≤ ∫⁻ x,centeredBox r ((v x+·) ⁻¹' S)+ENNReal.ofReal (E/(2*r)) ∂P := by
          apply lintegral_mono_ae
          filter_upwards [good] with x hx
          rw [centeredBox_translate r0 _ hs,centeredBox_translate r0 _ hs]
          have h := box_kernel_shift S (u x-r) (v x-r) width
          rw [show u x-r+2*r=u x+r by ring,show v x-r+2*r=v x+r by ring,sub_sub_sub_cancel_right] at h
          exact h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx width.le)))
        _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) pr
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (div_nonneg E0 width.le)] at h
    exact h
  have left := dir f g mf mg close
  have right := dir g f mg mf (close.mono fun x hx => by simpa only [abs_sub_comm (g x)] using hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms centeredBox_scale
#print axioms affine_box_rescale
#print axioms centeredBox_translate
#print axioms coupled_box_mass

end
end BanajiYu.Continue45
