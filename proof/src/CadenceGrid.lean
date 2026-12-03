import CadenceDilation

/-! A square-length sample has few pairs of nearby indices. All other
pairs are controlled by the inverse-distance covariance estimate. -/
namespace BanajiYu.Signed.Cadence
open Finset
open scoped BigOperators
noncomputable section

theorem near_count (i N K : ℕ) : ((range N).filter (fun j => j < i+K ∧ i < j+K)).card ≤ 2*K := by
  have sub : (range N).filter (fun j => j < i+K ∧ i < j+K) ⊆ Ico (i+1-K) (i+K) := by
    intro j hj
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨by omega,hl⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)

theorem grid_bound (N K : ℕ) (C : ℕ → ℕ → ℝ)
    (bd : ∀ i < N,∀ j < N,C i j ≤ 4)
    (far : ∀ i < N,∀ j < N,(i+K ≤ j ∨ j+K ≤ i) → C i j ≤ 8/(K:ℝ)) :
    (∑ i ∈ range N,∑ j ∈ range N,C i j) ≤ N*(8*(K:ℝ)+N*(8/(K:ℝ))) := by
  classical
  have row (i : ℕ) (hi : i<N) : (∑ j ∈ range N,C i j) ≤ 8*(K:ℝ)+N*(8/(K:ℝ)) := by
    let A := fun j => j < i+K ∧ i < j+K
    have per (j : ℕ) (hj : j∈range N) : C i j ≤ (if A j then 4 else 0)+8/(K:ℝ) := by
      by_cases h : A j
      · simp only [ite_eq_left h]
        linarith [bd i hi j (mem_range.mp hj),show 0 ≤ 8/(K:ℝ) by positivity]
      · simp only [ite_eq_right h,zero_add]
        apply far i hi j (mem_range.mp hj)
        dsimp [A] at h
        omega
    calc
      _ ≤ ∑ j ∈ range N,((if A j then (4:ℝ) else 0)+8/(K:ℝ)) := sum_le_sum per
      _ = ((range N).filter A).card*(4:ℝ)+(N:ℝ)*(8/(K:ℝ)) := by
        rw [sum_add_distrib,← sum_filter]
        simp only [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := by
        have count : (((range N).filter A).card:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast near_count i N K
        linarith
  calc
    _ ≤ ∑ _i ∈ range N,(8*(K:ℝ)+N*(8/(K:ℝ))) := sum_le_sum fun i hi => row i (mem_range.mp hi)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]

theorem square_grid (K : ℕ) (hK : 0<K) (C : ℕ → ℕ → ℝ)
    (bd : ∀ i < K^2,∀ j < K^2,C i j ≤ 4)
    (far : ∀ i < K^2,∀ j < K^2,(i+K ≤ j ∨ j+K ≤ i) → C i j ≤ 8/(K:ℝ)) :
    (∑ i ∈ range (K^2),∑ j ∈ range (K^2),C i j)/((K^2:ℕ):ℝ)^2 ≤ 16/(K:ℝ) := by
  have bound := grid_bound (K^2) K C bd far
  apply (div_le_div_of_nonneg_right bound (sq_nonneg _)).trans_eq
  have hp : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  field_simp
  ring

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.square_grid
