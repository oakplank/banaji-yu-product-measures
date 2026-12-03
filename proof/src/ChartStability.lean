import ChartInformation

/-! If every physical digit moves by at most one mesh, its bin entropy
changes by at most seven nats, uniformly over all finite original laws. -/
namespace BanajiYu.Chart
open Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem near_mean {b : ℝ} (hb : 0 < b) (L : ℕ) (d : A → ℝ) (p : PMF A) :
    binEntropy b d p ≤ (∫ a,nearInfo b L d p a ∂p.toMeasure)+(2*(L:ℝ)+1) := by
  rw [← mean_info,p.integral_eq_sum,p.integral_eq_sum]
  simpa only [smul_eq_mul] using near_information_cost hb L d p

theorem nearby_entropy {b : ℝ} (hb : 0 < b) (d e : A → ℝ) (p : PMF A) (near : ∀ a,|e a-d a| ≤ b) :
    binEntropy b d p ≤ binEntropy b e p+7 := by
  have bound : (∫ a,nearInfo b 3 d p a ∂p.toMeasure) ≤ binEntropy b e p := by
    rw [← mean_info,p.integral_eq_sum,p.integral_eq_sum]
    apply sum_le_sum
    intro a _
    change (p a).toReal*nearInfo b 3 d p a ≤ (p a).toReal*info b e p a
    rcases eq_or_lt_of_le (show 0 ≤ (p a).toReal from ENNReal.toReal_nonneg) with h|h
    · simp only [← h,zero_mul,le_refl]
    have atom : (p a).toReal ≤ binMass b e p (bin b (e a)) :=
      single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (mem_filter.mpr ⟨mem_univ a,rfl⟩)
    exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (h.trans_le atom)
      (nearby_bin_mass hb d e p near a))) h.le
  have h := near_mean hb 3 d p
  push_cast at h
  linarith

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.near_mean
#print axioms BanajiYu.Chart.nearby_entropy

