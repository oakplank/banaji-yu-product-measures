import ThinSeries
import CoupledPrefix
import Mathlib.Probability.Distributions.Uniform

/-! Every short interval fixes every retained fair bit in the prefix.
This counts the exact conditional probability, including missing marks. -/
namespace BanajiYu.Signed.Thin
open Set Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal
noncomputable section

def coins := digitMeasure (fun _ : ℕ => PMF.uniformOfFintype Bool)
instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

theorem coin_cylinder (s : Finset ℕ) (u : ℕ → Bool) :
    coins {v | ∀ i ∈ s,v i=u i}=(2:ℝ≥0∞)⁻¹^s.card := by
  let cells := fun i : ℕ => ({u i} : Set Bool)
  have same : {v : ℕ → Bool | ∀ i ∈ s,v i=u i}=(s:Set ℕ).pi cells := by
    ext v
    simp [cells,Set.mem_pi]
  rw [same,coins,digitMeasure,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (u i))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,
    Fintype.card_bool,Nat.cast_ofNat,prod_const]

theorem coin_ball (f : (ℕ → Bool) → ℝ) (s : Finset ℕ) (r y : ℝ)
    (sep : ∀ u v,(∃ j ∈ s,u j ≠ v j) → 2*r ≤ |f u-f v|) :
    coins {u | f u ∈ Metric.ball y r} ≤ (2:ℝ≥0∞)⁻¹^s.card := by
  classical
  let E := {u | f u ∈ Metric.ball y r}
  rcases E.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · change coins E ≤ _
    rw [empty,measure_empty]
    exact bot_le
  have sub : E ⊆ {u | ∀ j ∈ s,u j=v j} := by
    intro u hu j hj
    by_contra ne
    have bound := sep u v ⟨j,hj,ne⟩
    have hu' : |f u-y| < r := hu
    have hv' : |f v-y| < r := hv
    have tri := abs_sub_le (f u) y (f v)
    rw [abs_sub_comm y (f v)] at tri
    linarith
  exact (measure_mono sub).trans_eq (coin_cylinder s v)

def markedPrefix (a : ℕ → ℝ) (n : ℕ) := (range n).filter fun j => a j ≠ 0

theorem binary_ball {a : ℕ → ℝ} (summ : Summable fun j => |a j|) (n : ℕ) (r y : ℝ)
    (lower : ∀ j ∈ markedPrefix a n,2*r ≤ 2/3*|a j|)
    (decay : ∀ j ∈ markedPrefix a n,∀ k : ℕ,|a (k+(j+1))| ≤ (|a j|/4)*(1/4:ℝ)^k) :
    coins {u | binary a u ∈ Metric.ball y r} ≤ (2:ℝ≥0∞)⁻¹^(markedPrefix a n).card := by
  classical
  apply coin_ball
  intro u v ex
  let j := Nat.find ex
  have h := Nat.find_spec ex
  change j ∈ markedPrefix a n ∧ u j ≠ v j at h
  have before (i : ℕ) (hi : i < j) : bit (a i) (u i)=bit (a i) (v i) := by
    by_cases z : a i=0
    · cases u i <;> cases v i <;> simp [bit,z]
    have mem : i ∈ markedPrefix a n := mem_filter.mpr ⟨mem_range.mpr
      (hi.trans (mem_range.mp (mem_filter.mp h.1).1)),z⟩
    have eqn : u i=v i := by
      by_contra ne
      exact Nat.find_min ex hi ⟨mem,ne⟩
    rw [eqn]
  exact (lower j h.1).trans (first_bit_gap summ u v j before h.2 (decay j h.1))

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.coin_cylinder
#print axioms BanajiYu.Signed.Thin.binary_ball
