import ConditionalReciprocal

/-! Finitely many coordinate exponents and constants give one common
positive interval exponent on every radius. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory Metric
open scoped ENNReal NNReal
noncomputable section

theorem common_interval_power {I : Type*} [Fintype I] [Nonempty I] (ν : I → Measure ℝ)
    [∀ i,IsProbabilityMeasure (ν i)] (obs : ∀ i,∃ (s : ℝ) (K : ℝ≥0),0 < s ∧
      ∀ y a,0 < a → ν i (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) :
    ∃ (s : ℝ) (K : ℝ≥0),0 < s ∧ ∀ i y a,0 < a → ν i (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s) := by
  classical
  choose t B ht bound using obs
  let s := (univ : Finset I).inf' univ_nonempty t
  let V := (univ : Finset I).sup' univ_nonempty B
  let K := max 1 V
  have pos : 0 < s := (lt_inf'_iff (univ_nonempty : (univ : Finset I).Nonempty)).mpr fun i _ => ht i
  refine ⟨s,K,pos,?_⟩
  intro i y a ha
  by_cases small : a ≤ 1
  · have p := Real.rpow_le_rpow_of_exponent_ge ha small (show s ≤ t i from inf'_le t (mem_univ i))
    have k : (B i:ℝ) ≤ (K:ℝ) := by exact_mod_cast (le_sup' B (mem_univ i)).trans (le_max_right 1 V)
    exact (bound i y a ha).trans (ENNReal.ofReal_le_ofReal (mul_le_mul k p (Real.rpow_nonneg ha.le _) K.coe_nonneg))
  · have k : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast le_max_left (1:ℝ≥0) V
    have p : 1 ≤ a^s := Real.one_le_rpow (le_of_not_ge small) pos.le
    apply (prob_le_one (μ := ν i) (s := ball y a)).trans
    exact ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le k p)

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.common_interval_power
