import RetainedCoding
import MarkedTransfer

/-! Actual iid macro labels and their pointwise physical time indices give
a dimension estimate for the original, unthinned scalar law. -/
namespace BanajiYu.Signed.Mask
open Finset MeasureTheory ProbabilityTheory Prefix Mark Components
open scoped ENNReal BigOperators
noncomputable section

theorem finite_bound {S : Type*} [Fintype S] {A : S → Type*} [∀ s,Fintype (A s)] (d : (s : S) → A s → ℝ) :
    ∃ M ≥ (0:ℝ), ∀ s w,|d s w| ≤ M := by
  classical
  refine ⟨∑ s,∑ w,|d s w|,sum_nonneg (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _),?_⟩
  intro s w
  exact (single_le_sum (f := fun w => |d s w|) (fun _ _ => abs_nonneg _) (mem_univ w)).trans
    (single_le_sum (f := fun s => ∑ w,|d s w|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s))

variable {S Y Ω U : Type*} [Fintype S] [Fintype Y] [MeasurableSpace Ω] [MeasurableSpace U]
  [MeasurableSpace (Option Y)] [MeasurableSingletonClass (Option Y)]
  {A : S → Type*} [∀ s,Fintype (A s)] [∀ s,MeasurableSpace (A s)] [∀ s,MeasurableSingletonClass (A s)]
  (p : ∀ s,PMF (A s)) (d : (s : S) → A s → ℝ) {B H : ℕ} (θ : Ω → ℕ → S) (t : Y → Fin H → S)
  (P : Measure Ω) (V : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure V]
  (π : PMF (Option Y)) (z : Ω × U → ℕ → Option Y)

theorem retained_dimension (hp : 0<B+H) {T D : ℝ} (hT : 0<T) (mt : Measurable z)
    (iid : (P.prod V).map z = digitMeasure (fun _ : ℕ => π))
    (matchTime : ∀ q,Matched (θ q.1) t (z q) B)
    (hgap : ∀ ω,ExponentialGap T D (fun j => d (θ ω j))) :
    ∀ᵐ ω ∂P,LowerBound (fullScalarLaw (Real.exp (-T)) (fun j => d (θ ω j)) (fun j => p (θ ω j)))
      (ENNReal.ofReal (min 1 ((∑ r,(π r).toReal*nats (letterLaw (fun y => rowLaw p (t y)) r))/(((B+H:ℕ):ℝ)*T)))) := by
  let N := B+H
  let τ := (N:ℝ)*T
  let β := Real.exp (-T)
  let δ := letterDigit (fun y w => β^B*rowDigit d β (t y) w)
  let q := letterLaw (fun y => rowLaw p (t y))
  obtain ⟨M,hM,bd⟩ := finite_bound d
  obtain ⟨K,hK,bk⟩ := finite_bound δ
  let ref := fun s => (p s).support_nonempty.choose
  have hτ : 0<τ := mul_pos (Nat.cast_pos.mpr hp) hT
  have power : Real.exp (-τ) = β^N := by
    change Real.exp (-((N:ℝ)*T)) = Real.exp (-T)^N
    rw [← Real.exp_nat_mul]; congr 1; ring
  let rad := max (K/(1-Real.exp (-τ))) 1
  have diam : 1 ≤ 2*rad := by have h : 1 ≤ rad := le_max_right _ _; linarith
  have data (v : Ω × U) := retained_law_gap p d (θ v.1) t (z v) hp hT hM bd ref (matchTime v) (hgap v.1)
  refine marked_scalar_transfer P V π δ q (D := (N:ℝ)*D) hτ hK (le_max_left _ _) diam bk z mt iid
    (Filter.Eventually.of_forall fun v => (data v).2) (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
    (fun ω j => d (θ ω j)) (fun ω j => bd (θ ω j)) (fun ω j => p (θ ω j)) (fun v => selectedTicks B H (z v)) ?_
  apply Filter.Eventually.of_forall
  intro v
  change _ = fullScalarLaw (Real.exp (-τ)) (fun j => δ (z v j)) (fun j => q (z v j))
  rw [power]
  exact (data v).1

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.retained_dimension
