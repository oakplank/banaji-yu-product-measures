import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! Normalize the surviving thick law. Its interval bound loses at
most a factor of two once the discarded mass is at most one half. -/
namespace BanajiYu.Signed.Bands
open Set MeasureTheory
open scoped ENNReal
noncomputable section
variable {α : Type*} [MeasurableSpace α]

theorem normalize_window (μ ν ξ : Measure α) [IsProbabilityMeasure μ] (split : μ=ν+ξ)
    {M : ℝ} (lost : ξ.real univ≤1/2) (B : ℝ → Set α) (bound : ∀ y,ν.real (B y)≤M) :
    ∃ (goodLaw : Measure α) (a : ℝ),IsProbabilityMeasure goodLaw ∧ 1/2≤a ∧ a≤1 ∧
      μ=ENNReal.ofReal a • goodLaw+ξ ∧ ∀ y,goodLaw (B y)≤ENNReal.ofReal (2*M) := by
  have nle : ν≤μ := by rw [split]; exact Measure.le_iff.mpr (fun E _ => by rw [Measure.add_apply]; exact le_self_add)
  have xle : ξ≤μ := by rw [split]; exact Measure.le_iff.mpr (fun E _ => by rw [Measure.add_apply]; exact le_add_self)
  let := isFiniteMeasure_of_le μ nle
  let := isFiniteMeasure_of_le μ xle
  let a := ν.real univ
  have total : a+ξ.real univ=1 := by
    change ν.real univ+ξ.real univ=1
    rw [← measureReal_add_apply,← split]
    simp [measureReal_def]
  have amin : 1/2≤a := by linarith
  have apos : 0<a := by linarith
  have amax : a≤1 := by linarith [measureReal_nonneg (μ := ξ) (s := univ)]
  have an : ENNReal.ofReal a≠0 := (ENNReal.ofReal_pos.mpr apos).ne'
  have ae : ENNReal.ofReal a=ν univ := ofReal_measureReal (μ := ν) (s := univ) (measure_ne_top _ _)
  let goodLaw := (ENNReal.ofReal a)⁻¹ • ν
  have pi : IsProbabilityMeasure goodLaw := ⟨by
    change ((ENNReal.ofReal a)⁻¹ • ν) univ=1
    rw [Measure.smul_apply,smul_eq_mul,← ae,ENNReal.inv_mul_cancel an ENNReal.ofReal_ne_top]⟩
  refine ⟨goodLaw,a,pi,amin,amax,?_,?_⟩
  · change μ=ENNReal.ofReal a • ((ENNReal.ofReal a)⁻¹ • ν)+ξ
    rwa [smul_smul,ENNReal.mul_inv_cancel an ENNReal.ofReal_ne_top,one_smul]
  · intro y
    have iv : a⁻¹≤2 := (inv_le_iff_one_le_mul₀ apos).mpr (by linarith)
    have h : goodLaw.real (B y)≤2*M := by
      change ((ENNReal.ofReal a)⁻¹ • ν).real (B y)≤_
      rw [measureReal_ennreal_smul_apply,ENNReal.toReal_inv,ENNReal.toReal_ofReal apos.le]
      exact mul_le_mul iv (bound y) measureReal_nonneg (by norm_num)
    exact (ofReal_measureReal (μ := goodLaw) (s := B y) (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal h)
end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.normalize_window
