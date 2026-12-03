import CadenceSamples

/-! The mean square is taken on the actual physical path law and on a
positive interval of cadences. No separate spectral theorem is required. -/
namespace BanajiYu.Signed.Cadence
open Set Finset Filter MeasureTheory
open scoped Interval BigOperators Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] (F : Flow P)

def discrepancy (f : X → ℝ) (m N : ℕ) (z : ℝ × X) := (∑ i ∈ range N,sample F f m i z)/N
def secondMoment (f : X → ℝ) (m N : ℕ) (t : ℝ) := ∫ x,(discrepancy F f m N (t,x))^2 ∂P

omit [IsProbabilityMeasure P] in
theorem discrepancy_measurable {f : X → ℝ} (mf : Measurable f) (m N : ℕ) : Measurable (discrepancy F f m N) :=
  ((range N).measurable_fun_sum fun i _ => measurable_sample F mf m i).div_const _

theorem secondMoment_measurable {f : X → ℝ} (mf : Measurable f) (m N : ℕ) : Measurable (secondMoment F f m N) :=
  (((discrepancy_measurable F mf m N).pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

omit [IsProbabilityMeasure P] in
theorem secondMoment_nonneg (f : X → ℝ) (m N : ℕ) (t : ℝ) : 0 ≤ secondMoment F f m N t := integral_nonneg fun _ => sq_nonneg _

theorem secondMoment_expansion {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) (m N : ℕ) (t : ℝ) :
    secondMoment F f m N t = (∑ i ∈ range N,∑ j ∈ range N,pairMean F f m i j t)/(N:ℝ)^2 := by
  let H := fun i j (x : X) => sample F f m i (t,x)*sample F f m j (t,x)
  have hI (i j : ℕ) : Integrable (H i j) P := sample_product_integrable F mf hf m i j t
  have rI (i : ℕ) : Integrable (fun x => ∑ j ∈ range N,H i j x) P := integrable_finsetSum _ fun j _ => hI i j
  have per (x : X) : (discrepancy F f m N (t,x))^2 = (∑ i ∈ range N,∑ j ∈ range N,H i j x)/(N:ℝ)^2 := by
    rw [discrepancy,div_pow,pow_two,sum_mul]
    simp only [H,mul_sum]
  rw [secondMoment]
  simp_rw [per]
  rw [integral_div,integral_finsetSum _ (fun i _ => rI i)]
  simp_rw [integral_finsetSum _ (fun _ _ => hI _ _)]
  rfl

theorem cadence_expansion {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) (m N : ℕ) :
    (∫ t in (1:ℝ)..2,secondMoment F f m N t) = (∑ i ∈ range N,∑ j ∈ range N,pairValue F f m i j)/(N:ℝ)^2 := by
  let H := fun i j => pairMean F f m i j
  have hI (i j : ℕ) : IntervalIntegrable (H i j) volume 1 2 :=
    bounded_interval (measurable_pairMean F mf m i j) (pairMean_bound F mf hf m i j) 1 2
  have rI (i : ℕ) : IntervalIntegrable (fun t => ∑ j ∈ range N,H i j t) volume 1 2 := by
    have eqn : (∑ j ∈ range N,H i j) = (fun t => ∑ j ∈ range N,H i j t) :=
      funext fun t => Finset.sum_apply t _ _
    rw [← eqn]
    exact IntervalIntegrable.sum (range N) (fun j _ => hI i j)
  simp_rw [secondMoment_expansion F mf hf m N]
  change (∫ t in (1:ℝ)..2,(∑ i ∈ range N,∑ j ∈ range N,H i j t)/(N:ℝ)^2)=_
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun i _ => rI i)]
  simp_rw [intervalIntegral.integral_finsetSum (fun _ _ => hI _ _)]
  rfl

theorem actual_squared_discrepancy {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1)
    {m K : ℕ} (hm : 0 < m) (hK : 1 < K) :
    (∫ t in (1:ℝ)..2,secondMoment F f m (K^2) t) ≤ 16/(K:ℝ) := by
  rw [cadence_expansion F mf hf]
  apply square_grid K (Nat.zero_lt_of_lt hK) _ (fun i _ j _ => pairValue_bound F mf hf m i j)
  intro i _ j _ h
  rcases h with h|h
  · exact pairValue_far F mf hf hm hK h
  · rw [pairValue_symm F f m i j]
    exact pairValue_far F mf hf hm hK h

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.actual_squared_discrepancy
