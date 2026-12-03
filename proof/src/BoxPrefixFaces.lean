import ProductCutLaw
import Mathlib.Tactic

/-! Replacing a test on the realized vector by the same box test on
a private prefix can only change the answer near a face of the box. -/
namespace BanajiYu.Signed.Bands
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def rectangle (a b : I → ℝ) := Set.univ.pi (fun i => Ioo (a i) (b i))
omit [Fintype I] in
theorem rectangle_mem {a b x : I → ℝ} : x∈rectangle a b ↔ ∀ i,a i<x i ∧ x i<b i := by simp [rectangle,Set.mem_pi]
theorem rectangle_open (a b : I → ℝ) : IsOpen (rectangle a b) := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

omit [Fintype I] in
theorem mismatch_near_face {a b x y : I → ℝ} {d : ℝ} (close : ∀ i,|x i-y i|≤d)
    (mismatch : ¬(x∈rectangle a b ↔ y∈rectangle a b)) :
    ∃ i,|x i-a i|≤d ∨ |x i-b i|≤d := by
  by_contra! far
  apply mismatch
  rw [rectangle_mem,rectangle_mem]
  have along (i : I) (z : ℝ) (avoid : d < |x i-z|) : (z<x i ↔ z<y i) ∧ (x i<z ↔ y i<z) := by
    have bounds := abs_le.mp (close i)
    rcases lt_or_ge (x i) z with left|right
    · rw [abs_of_neg (sub_neg.mpr left)] at avoid
      constructor <;> constructor <;> intro h <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr right)] at avoid
      have pos := (abs_nonneg (x i-y i)).trans (close i)
      constructor <;> constructor <;> intro h <;> linarith
  exact forall_congr' fun i => and_congr (along i _ (far i).1).1 (along i _ (far i).2).2

theorem face_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : I → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (X Y : Ω → I → ℝ) (law : MeasurePreserving X P (Measure.pi μ)) (a b : I → ℝ) {d s K : ℝ} (dd : 0<d) (hK : 0≤K)
    (close : ∀ᵐ z ∂P,∀ i,|X z i-Y z i|≤d)
    (frost : ∀ i t r,0<r → μ i (Metric.ball t r)≤ENNReal.ofReal (K*r^s)) :
    P {z | ¬(X z∈rectangle a b ↔ Y z∈rectangle a b)}≤ENNReal.ofReal (2*Fintype.card I*K*(2*d)^s) := by
  let A := fun i (t : ℝ) => {z : Ω | |X z i-t|≤d}
  have one (i : I) (t : ℝ) : P (A i t)≤ENNReal.ofReal (K*(2*d)^s) := by
    have mp := (measurePreserving_eval μ i).comp law
    have sub : A i t⊆(fun z => X z i) ⁻¹' Metric.ball t (2*d) := by
      intro z hz
      apply Metric.mem_ball.mpr
      rw [Real.dist_eq]
      exact (show |X z i-t|≤d from hz).trans_lt (by linarith)
    exact (measure_mono sub).trans ((mp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet).le.trans (frost i t _ (by positivity)))
  have sub : {z | ¬(X z∈rectangle a b ↔ Y z∈rectangle a b)}≤ᵐ[P] ⋃ i,A i (a i) ∪ A i (b i) := by
    filter_upwards [close] with z hz
    intro bad
    obtain ⟨i,h⟩ := mismatch_near_face hz bad
    exact mem_iUnion.mpr ⟨i,h⟩
  have np : 0≤K*(2*d)^s := mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  calc
    _ ≤ _ := measure_mono_ae sub
    _ ≤ ∑ i,P (A i (a i) ∪ A i (b i)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : I, (ENNReal.ofReal (K*(2*d)^s)+ENNReal.ofReal (K*(2*d)^s)) := sum_le_sum fun i _ =>
      (measure_union_le _ _).trans (add_le_add (one i _) (one i _))
    _ = _ := by
      rw [← ENNReal.ofReal_add np np]
      simp only [sum_const,card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring
end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.mismatch_near_face
#print axioms BanajiYu.Signed.Bands.face_error
