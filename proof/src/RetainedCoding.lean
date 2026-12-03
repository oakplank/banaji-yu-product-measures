import BlockSeparation
import PayloadRow

/-! The observed macro law equals the selected part of the physical digit
series, and every distinct observed prefix has the inherited separation. -/
namespace BanajiYu.Signed.Mask
open Finset Prefix TailMass MeasureTheory ProbabilityTheory Mark Filter
open scoped BigOperators ENNReal Topology
noncomputable section
variable {S Y : Type*} {A : S → Type*} [∀ s,Fintype (A s)] [∀ s,MeasurableSpace (A s)]
    [∀ s,MeasurableSingletonClass (A s)] (p : ∀ s,PMF (A s)) (d : (s : S) → A s → ℝ)
    {B H : ℕ} (θ : ℕ → S) (t : Y → Fin H → S) (z : ℕ → Option Y)

def selectedTicks (B H : ℕ) (z : ℕ → Option Y) : Set ℕ := {j | (z (j/(B+H))).isSome = true ∧ B ≤ j%(B+H)}

abbrev statesAt (B H : ℕ) (θ : ℕ → S) (j : ℕ) := fun i : Fin (B+H) => θ (j*(B+H)+i.val)
def Matched (B : ℕ) := ∀ j y,z j=some y → suffix B (statesAt B H θ j) = t y

private lemma selected_iff (hp : 0<B+H) (j : ℕ) (i : Fin (B+H)) :
    j*(B+H)+i.val ∈ selectedTicks B H z ↔ (z j).isSome = true ∧ B ≤ i.val := by
  have div : (j*(B+H)+i.val)/(B+H)=j := by rw [Nat.mul_comm j,Nat.mul_add_div hp,Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  exact (show _ ↔ _ by simp only [selectedTicks,Set.mem_ofPred_eq,div,Nat.mul_add_mod_of_lt i.isLt])

theorem retained_law_gap (hp : 0 < B+H) {T D M : ℝ} (hT : 0<T) (hM : 0 ≤ M) (bound : ∀ s v,|d s v| ≤ M)
    (ref : ∀ s,A s) (hmatch : Matched θ t z B) (gap : ExponentialGap T D (fun j => d (θ j))) :
    let β := Real.exp (-T)
    let δ := letterDigit (fun y w => β^B*rowDigit d β (t y) w)
    let q := letterLaw (fun y => rowLaw p (t y))
    (digitMeasure (fun j => p (θ j))).map (part β (fun j => d (θ j)) (selectedTicks B H z)) =
        fullScalarLaw (β^(B+H)) (fun j => δ (z j)) (fun j => q (z j)) ∧
      ExponentialGap (((B+H:ℕ):ℝ)*T) (((B+H:ℕ):ℝ)*D) (fun j => δ (z j)) := by
  classical
  let N := B+H
  let : NeZero (B+H) := ⟨hp.ne'⟩
  let β := Real.exp (-T)
  let I := selectedTicks B H z
  let digits := fun j => d (θ j)
  let prob := fun j => p (θ j)
  let f := fun j => letterDigit (fun y w => β^B*rowDigit d β (t y) w) (z j)
  let q := fun j => letterLaw (fun y => rowLaw p (t y)) (z j)
  let E (j : ℕ) := physical_row p d β (statesAt B H θ j) t (z j) (hmatch j) (fun i => ref (θ (j*N+i)))
  let kept (j : ℕ) (w : A (θ j)) := if j ∈ I then digits j w else 0
  have hkept (j : ℕ) (w : A (θ j)) : |kept j w| ≤ M := by by_cases e : j ∈ I <;> simp [kept,e,digits,bound,hM]
  have original : (digitMeasure prob).map (part β digits I) = fullScalarLaw β kept prob := by
    apply congrArg (digitMeasure prob).map
    funext w
    apply tsum_congr
    intro j
    by_cases e : j ∈ I <;> simp [kept,Set.indicator,e]
  have row (j : ℕ) (w : Block (fun j => A (θ j)) N j) :
      blockDigit N β kept j w = trimmed d β B (z j).isSome (statesAt B H θ j) w := by
    unfold blockDigit trimmed
    apply sum_congr rfl
    intro i _
    change β^i.val*(if j*(B+H)+i.val ∈ selectedTicks B H z then d (θ (j*(B+H)+i.val)) (w i) else 0) =
      (if (z j).isSome = true ∧ B ≤ i.val then β^i.val*d (θ (j*(B+H)+i.val)) (w i) else 0)
    have e := selected_iff z hp j i
    by_cases h : (z j).isSome = true ∧ B ≤ i.val
    · rw [ite_eq_left (e.mpr h),ite_eq_left h]
    · rw [ite_eq_right (e.not.mpr h),ite_eq_right h,mul_zero]
  constructor
  · change _ = fullScalarLaw (β^N) f q
    rw [original,blocked_scalar_law N (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)) kept prob hkept]
    exact scalar_push _ _ _ _ q (fun j => (E j).project) (fun j => (E j).marginal)
      (fun j w => (row j w).trans ((E j).selected w))
  · exact section_gap _ _ _ f (fun j => (E j).restore) (fun j => (E j).restore_inj)
      (fun j => (E j).constant) (fun j => (E j).fill) (blocked_gap N hp T D digits gap)

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.retained_law_gap
