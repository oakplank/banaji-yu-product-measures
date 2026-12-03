import ThinConditionalPower
import ThinRedraw

/-! Keeping every fair orientation leaves one independent binary series.
The finite set of original commutators controls all its changing sizes. -/
namespace BanajiYu.Signed.Thin
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section

def discount (σ : ℕ → ℝ) (j : ℕ) := ∏ t ∈ range j,σ t
def coefficient (σ d : ℕ → ℝ) (j : ℕ) := discount σ j*d j

theorem discount_le {σ : ℕ → ℝ} {a : ℝ} (upper : ∀ j,|σ j| ≤ a) (n : ℕ) : |discount σ n| ≤ a^n := by
  simp only [discount,Finset.abs_prod]
  simpa only [prod_const,card_range] using prod_le_prod₀ (s := range n) (fun i _ => abs_nonneg (σ i)) (fun i _ => upper i)

theorem discount_ge {σ : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (lower : ∀ j,ρ ≤ |σ j|) (n : ℕ) : ρ^n ≤ |discount σ n| := by
  simp only [discount,Finset.abs_prod]
  simpa only [prod_const,card_range] using prod_le_prod₀ (s := range n) (fun _ _ => hρ) (fun i _ => lower i)

theorem coefficient_decay {σ d : ℕ → ℝ} {D d₀ ρ : ℝ} (hd₀ : 0 < d₀) (hρ : 0 < ρ)
    (floorS : ∀ j,ρ ≤ |σ j|) (smallS : ∀ j,|σ j| ≤ 1/4) (smallD : ∀ j,|σ j| *D ≤ d₀/4)
    (ceilD : ∀ j,|d j| ≤ D) (floorD : ∀ j,d j ≠ 0 → d₀ ≤ |d j|) :
    Summable (fun j => |coefficient σ d j|) ∧
    (∀ j,coefficient σ d j ≠ 0 → d₀*ρ^j ≤ |coefficient σ d j|) ∧
    ∀ j,coefficient σ d j ≠ 0 → ∀ k : ℕ,|coefficient σ d (k+(j+1))| ≤ (|coefficient σ d j|/4)*(1/4:ℝ)^k := by
  have upper (j : ℕ) := discount_le smallS j
  have lo (j : ℕ) := discount_ge hρ.le floorS j
  have nz (j : ℕ) (h : coefficient σ d j ≠ 0) : d j ≠ 0 := (mul_ne_zero_iff.mp h).2
  refine ⟨?_,?_,?_⟩
  · apply ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) < 1)).summable.mul_right D).of_norm_bounded
    intro j
    simpa only [Real.norm_eq_abs,abs_abs,coefficient,abs_mul] using mul_le_mul (upper j) (ceilD j) (abs_nonneg _) (by positivity)
  · intro j hj
    rw [coefficient,abs_mul,mul_comm d₀]
    exact mul_le_mul (lo j) (floorD j (nz j hj)) hd₀.le (abs_nonneg _)
  · intro j hj k
    let t := fun i => σ (j+1+i)
    have more : discount σ (k+(j+1))=discount σ j*σ j*discount t k := by
      rw [Nat.add_comm k,discount,prod_range_add,prod_range_succ]
      rfl
    have last := discount_le (σ := t) (fun i => smallS (j+1+i)) k
    have mid := (smallD j).trans (div_le_div_of_nonneg_right (floorD j (nz j hj)) (by norm_num))
    simp only [coefficient,more,abs_mul]
    calc
      _ ≤ |discount σ j| *|σ j| *(1/4:ℝ)^k*D :=
        mul_le_mul (mul_le_mul_of_nonneg_left last (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (ceilD _) (abs_nonneg _) (by positivity)
      _ = |discount σ j| *(|σ j| *D)*(1/4:ℝ)^k := by ring
      _ ≤ |discount σ j| *(|d j|/4)*(1/4:ℝ)^k := by gcongr
      _ = _ := by ring

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.coefficient_decay
