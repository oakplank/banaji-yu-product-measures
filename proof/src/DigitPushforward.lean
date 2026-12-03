import RetainedSum
import EntropyBlocks

/-! Subsequence and coordinate maps of the actual product digit law. -/
namespace BanajiYu.Signed.Mask
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal BigOperators
noncomputable section

theorem product_subsequence {I J : Type*} {A : I → Type*} [∀ i,MeasurableSpace (A i)]
    (μ : (i : I) → Measure (A i)) [∀ i,IsProbabilityMeasure (μ i)] (e : J → I) (he : Function.Injective e) :
    (Measure.infinitePi μ).map (fun w (j : J) => w (e j)) = Measure.infinitePi (fun j => μ (e j)) := by
  have h := iIndepFun_infinitePi (P := μ) (X := fun _ x => x) (fun _ => measurable_id)
  have sub := h.precomp he
  exact (sub.map_fun_eq_infinitePi_map (fun j => measurable_pi_apply (e j))).trans
    (congrArg Measure.infinitePi (funext fun j => Measure.infinitePi_map_eval μ (e j)))

theorem product_word {I : Type*} [Fintype I] {A : I → Type*} [∀ i,Fintype (A i)]
    [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] (p : ∀ i,PMF (A i)) :
    (wordLaw p).toMeasure = Measure.infinitePi (fun i => (p i).toMeasure) := by
  apply Measure.ext_of_singleton
  intro w
  simp only [Measure.infinitePi_eq_pi,Measure.pi_singleton,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),wordLaw_apply]

variable {A B : ℕ → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
  [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,MeasurableSpace (B i)] [∀ i,MeasurableSingletonClass (B i)]

theorem scalar_push (b : ℝ) (d : (j : ℕ) → A j → ℝ) (f : (j : ℕ) → B j → ℝ)
    (p : (j : ℕ) → PMF (A j)) (q : (j : ℕ) → PMF (B j)) (π : (j : ℕ) → A j → B j)
    (law : ∀ j,(p j).toMeasure.map (π j) = (q j).toMeasure) (matchDigit : ∀ j u,d j u = f j (π j u)) :
    fullScalarLaw b d p = fullScalarLaw b f q := by
  let drop := fun (w : (j : ℕ) → A j) (j : ℕ) => π j (w j)
  have m : Measurable drop := Measurable.of_eval fun j => (measurable_of_finite (π j)).comp (measurable_pi_apply j)
  have dist : (digitMeasure p).map drop = digitMeasure q :=
    (Measure.infinitePi_map_pi _ (fun j => measurable_of_finite (π j))).trans (congrArg Measure.infinitePi (funext law))
  have h : Measurable (fun (w : (j : ℕ) → B j) => ∑' j,b^j*f j (w j)) :=
    Measurable.tsum fun j => measurable_const.mul ((measurable_of_finite (f j)).comp (measurable_pi_apply j))
  unfold fullScalarLaw
  rw [← dist,Measure.map_map h m]
  exact congrArg (digitMeasure p).map (funext fun w => tsum_congr fun j => congrArg (b^j * ·) (matchDigit j (w j)))

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.product_subsequence
#print axioms BanajiYu.Signed.Mask.product_word
#print axioms BanajiYu.Signed.Mask.scalar_push
