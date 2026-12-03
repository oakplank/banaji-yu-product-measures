import ProductMeasures

/-! The authors' strict sum condition permits restriction to active factors. Each
deleted factor still acts by an independent nonzero dilation almost surely. -/
namespace BanajiYu.Signed
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

noncomputable section

theorem productLaw_ac_of_delete {n : ℕ} (μ : Fin (n+1) → Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (j : Fin (n+1)) (nz : ∀ᵐ x ∂μ j, x ≠ 0)
    (active : productLaw (fun i => μ (j.succAbove i)) ≪ volume) : productLaw μ ≪ volume := by
  let ν := Measure.pi fun i => μ (j.succAbove i)
  let f := fun p : ℝ × (Fin n → ℝ) => p.1 * ∏ i, p.2 i
  have hf : Measurable f := by dsimp [f]; fun_prop
  have split := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ) μ j
  have ids : ((μ j).prod ν).map f = productLaw μ := by
    change ((μ j).prod (Measure.pi fun i => μ (j.succAbove i))).map f = _
    rw [← split.map_eq, Measure.map_map hf split.measurable]
    congr 1
    funext x
    exact (Fin.prod_univ_succAbove x j).symm
  rw [← ids]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  calc
    _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ j := by
      apply lintegral_congr_ae
      filter_upwards [nz] with x hx
      let B := (fun y : ℝ => x*y) ⁻¹' s
      have hB : MeasurableSet B := (measurable_const.mul measurable_id) hs
      have null : volume B = 0 := by
        dsimp [B]
        rw [Real.volume_preimage_mul_left hx,hs0,mul_zero]
      have h := active null
      rw [productLaw, Measure.map_apply (by fun_prop) hB] at h
      exact h
    _ = 0 := by simp

/-- Logical reduction of the original target. The forward implication does not
solve the active-factor assertion on the right. -/
theorem conjecture46_iff_active : Conjecture46 ↔
    ∀ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, SelfSimilarLaw (μ i)) →
      (∀ i, (μ i).support ⊆ Ioi 0) → (∀ i, 0 < lowerCorrelationDimension (μ i)) →
      1 < ∑ i, lowerCorrelationDimension (μ i) → productLaw μ ≪ volume := by
  constructor
  · intro h n μ hm hp _ hs
    exact h n μ hm hp hs
  · intro h n
    induction n with
    | zero => intro μ _ _ hs; norm_num at hs
    | succ n ih =>
      intro μ hm hp hs
      by_cases allPos : ∀ i, 0 < lowerCorrelationDimension (μ i)
      · exact h _ μ hm hp allPos hs
      push Not at allPos
      obtain ⟨i,hi⟩ := allPos
      let inst (i) : IsProbabilityMeasure (μ i) := (hm i).1
      apply productLaw_ac_of_delete μ i
      · filter_upwards [(μ i).support_mem_ae] with x hx
        exact (hp i hx).ne'
      · apply ih _ (fun j => hm _) (fun j => hp _)
        rw [Fin.sum_univ_succAbove (fun i => lowerCorrelationDimension (μ i)) i] at hs
        linarith

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.productLaw_ac_of_delete
#print axioms BanajiYu.Signed.conjecture46_iff_active

