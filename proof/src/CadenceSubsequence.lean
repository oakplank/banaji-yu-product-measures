import CadenceSquare

/-! On almost every positive cadence, almost every physical path has a
subsequence with no discrepancy between adjacent stride offsets. -/
namespace BanajiYu.Signed.Cadence
open Set Finset Filter MeasureTheory
open scoped Interval BigOperators Topology
noncomputable section
def cadenceLaw : Measure ℝ := volume.restrict (Ioc 1 2)
instance : IsProbabilityMeasure cadenceLaw := by constructor; norm_num [cadenceLaw,Real.volume_Ioc]

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] (F : Flow P)
omit [IsProbabilityMeasure P] in
theorem discrepancy_bound {f : X → ℝ} (hf : ∀ x,|f x| ≤ 1) (m N : ℕ) (z : ℝ × X) :
    |discrepancy F f m N z| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with hz|hn
  · simp [hz,discrepancy]
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [discrepancy,abs_div,abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ ∑ i ∈ range N,|sample F f m i z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range N,(2:ℝ) := sum_le_sum fun i _ => sample_bound F hf m i z
    _ = _ := by simp [mul_comm]

theorem cadence_subsequence {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1)
    {m : ℕ} (hm : 0 < m) : ∃ v : ℕ → ℕ,StrictMono v ∧ ∀ᵐ t ∂cadenceLaw,∀ᵐ x ∂P,
      Tendsto (fun j : ℕ => discrepancy F f m ((v j)^2) (t,x)^2) atTop (𝓝 0) := by
  let σ := cadenceLaw.prod P
  let G := fun (K : ℕ) (z : ℝ × X) => discrepancy F f m (K^2) z^2
  have nn (K : ℕ) (z : ℝ × X) : 0 ≤ G K z := sq_nonneg _
  have ig (K : ℕ) : Integrable (G K) σ := by
    apply Integrable.of_bound ((discrepancy_measurable F mf m (K^2)).pow_const 2).aestronglyMeasurable 4
    refine Eventually.of_forall fun z => ?_
    change |discrepancy F f m (K^2) z^2| ≤ 4
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (discrepancy F f m (K^2) z),discrepancy_bound F hf m (K^2) z,
      mul_self_le_mul_self (abs_nonneg (discrepancy F f m (K^2) z)) (discrepancy_bound F hf m (K^2) z)]
  have eqn (K : ℕ) : (∫ z,G K z ∂σ)=∫ t in (1:ℝ)..2,secondMoment F f m (K^2) t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),integral_prod _ (ig K)]
    rfl
  have lim : Tendsto (fun K : ℕ => ∫ z,G K z ∂σ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (16:ℝ))
      (Eventually.of_forall fun K => integral_nonneg (nn K))
    filter_upwards [eventually_gt_atTop (1:ℕ)] with K hK
    rw [eqn]
    exact actual_squared_discrepancy F mf hf hm hK
  have conv := Components.in_measure_of_mean_bound σ G G 0 ig nn
    (Eventually.of_forall fun K z => by rw [sub_zero,abs_of_nonneg (nn K z)]) lim
  obtain ⟨v,hv,h⟩ := conv.exists_seq_tendsto_ae
  exact ⟨v,hv,Measure.ae_ae_of_ae_prod h⟩

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.cadence_subsequence
