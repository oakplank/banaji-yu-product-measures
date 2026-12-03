import BoxSpatial

/-! Summable changes of actual box averages imply absolute continuity of the finite output law. -/
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BanajiYu.Continue45
noncomputable section

private theorem mass_steps (ν : ℕ → Measure ℝ) (e : ℕ → ℝ≥0∞)
    (step : ∀ n s, MeasurableSet s → ν (n+1) s ≤ ν n s + e n)
    (m j : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    ν (m+j) s ≤ ν m s + ∑ i ∈ Finset.range j, e (m+i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa only [Nat.add_succ,Finset.sum_range_succ,← add_assoc] using
      (step (m+j) s hs).trans (add_le_add ih (le_refl (e (m+j))))

/-- Positive mass close to the true compact image is enough. The test only
compares successive smoothing scales on measurable sets and allows mass loss. -/
theorem volume_pos_of_smoothing_steps {F : Set ℝ} (hF : IsCompact F)
    (ν : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ν n)] (ac : ∀ n, ν n ≪ volume)
    (e : ℕ → ℝ≥0∞) (hsum : ∑' n, e n ≠ ∞)
    (step : ∀ n s, MeasurableSet s → ν (n+1) s ≤ ν n s + e n)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) {c : ℝ≥0∞} (hc : 0 < c)
    (hit : ∃ᶠ n in atTop, c ≤ ν n (Metric.cthickening (r n) F)) :
    0 < volume F := by
  by_contra! h
  have hzero := nonpos_iff_eq_zero.mp h
  let tail (m : ℕ) := ∑' i, e (i+m)
  obtain ⟨m,hm⟩ : ∃ m, tail m < c :=
    ((ENNReal.tendsto_sum_nat_add e hsum).eventually (gt_mem_nhds hc)).exists
  have major : ∀ᶠ n in atTop, ν n (Metric.cthickening (r n) F) ≤
      ν m (Metric.cthickening (r n) F) + tail m := by
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (mass_steps ν e step m j _ Metric.isClosed_cthickening.measurableSet).trans
      (add_le_add le_rfl ?_)
    calc _ = ∑ i ∈ Finset.range j, e (i+m) := by simp only [Nat.add_comm m]
         _ ≤ tail m := ENNReal.sum_le_tsum (Finset.range j)
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := ν m) hF).comp hr
  have lower : c ≤ ν m F + tail m := ge_of_tendsto_of_frequently (ht.add_const (tail m))
    ((hit.and_eventually major).mono (fun n hn => hn.1.trans hn.2))
  rw [ac m hzero,zero_add] at lower
  exact (not_lt_of_ge lower) hm



theorem centeredBox_carried {r : ℝ} (hr : 0<r) : centeredBox r (Icc (-r) r)=1 := by
  let pr := centeredBox_probability hr
  rw [← measure_univ (μ := centeredBox r)]
  simp only [centeredBox,Measure.smul_apply,Measure.restrict_apply measurableSet_Icc,Measure.restrict_apply_univ,
    Set.inter_eq_right.mpr Ioc_subset_Icc_self]

theorem finite_box_near (μ : Measure ℝ) [IsFiniteMeasure μ] (F : Set ℝ) {r : ℝ} (hr : 0<r) :
    μ F≤(μ ∗ centeredBox r) (Metric.cthickening r F) := by
  let pr := centeredBox_probability hr
  rw [Measure.conv,Measure.map_apply (by fun_prop) Metric.isClosed_cthickening.measurableSet]
  calc
    _ = (μ.prod (centeredBox r)) (F ×ˢ Icc (-r) r) := by rw [Measure.prod_prod,centeredBox_carried hr,mul_one]
    _ ≤ _ := by
      apply measure_mono
      intro z hz
      exact Metric.mem_cthickening_of_dist_le _ z.1 _ _ hz.1 (by simpa [Real.dist_eq] using (abs_le.mpr hz.2 : |z.2|≤r))

theorem ac_of_summable_boxes (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℕ → ℝ) (pos : ∀ n,0<r n)
    (shrink : Tendsto r atTop (𝓝 0)) (e : ℕ → ℝ≥0∞) (finite : ∑' n,e n≠∞)
    (step : ∀ n E,MeasurableSet E → (μ ∗ centeredBox (r (n+1))) E≤(μ ∗ centeredBox (r n)) E+e n) :
    μ≪volume := by
  let pr (n) := centeredBox_probability (pos n)
  apply Measure.AbsolutelyContinuous.mk
  intro B mB null
  by_contra hn
  obtain ⟨F,sub,comp,positive⟩ := mB.exists_lt_isCompact_of_ne_top (measure_ne_top μ _) (zero_lt_iff.mpr hn)
  have ac (n : ℕ) : μ ∗ centeredBox (r n)≪volume := Measure.conv_absolutelyContinuous
    (show centeredBox (r n)≪volume by
      unfold centeredBox
      exact (Measure.AbsolutelyContinuous.rfl.smul_left _).trans Measure.restrict_le_self.absolutelyContinuous)
  have nonzero := volume_pos_of_smoothing_steps comp (fun n => μ ∗ centeredBox (r n)) ac e finite step r shrink positive
    (Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => finite_box_near μ F (pos n))))
  exact nonzero.ne' (measure_mono_null sub null)

end
end BanajiYu.Continue45
#print axioms BanajiYu.Continue45.volume_pos_of_smoothing_steps
#print axioms BanajiYu.Continue45.ac_of_summable_boxes
