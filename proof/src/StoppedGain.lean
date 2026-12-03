import HochmanMixture
import ShiftTailGain

/-! A deterministic surplus inequality for one stopped independent sum.
The tail is left in its own coordinates. The error is independent of both
resolutions, the coarse location and the prefix sample. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory
noncomputable section

/-- With γ = 0 the inequality holds for every bounded tail. A tail passing
the inverse theorem gains γ times the mass of the actual high-entropy rows. -/
theorem stopped_surplus (π θ : Measure ℝ) [IsProbabilityMeasure π] [IsProbabilityMeasure θ]
    {s R T ε γ : ℝ} (hπ : ∀ᵐ x ∂π, |x| ≤ R) (hθ : ∀ᵐ x ∂θ, |x| ≤ T)
    (hs : 0 < s) (j m L : ℕ) (hm : 0 < m) (hstop : s ≤ mesh j) (hL : mesh j ≤ (L:ℝ)*s)
    (hdiam : (L:ℝ) ≤ ε⁻¹) (gain : γ = 0 ∨ gainsAt θ m ε γ) :
    dyadicBits θ m*Real.log 2 + highInputMass π s R hπ j m ε * (γ*m*Real.log 2) ≤
      (dyadicBits (physicalSum π θ s) (j+m)-dyadicBits (physicalSum π θ s) j)*Real.log 2 +
        (Real.log (2*(⌈(L:ℝ)+T⌉₊:ℝ)+1)+4) + (Real.log 2+max 3 (2*(L:ℝ)+1)) := by
  classical
  let I := cells R j
  let w := coarseWeights π R hπ j
  let X := fun i : I => rowInput π s j i.val
  let Z := fun i : I => toPhysical ((X i) ∗ θ) s (i.val*mesh j)
  let C := Real.log 2+max 3 (2*(L:ℝ)+1)
  let H := dyadicBits θ m*Real.log 2
  let g := γ*m*Real.log 2
  let part := fun i : I => if ε < dyadicBits (X i) m/m then (w i).toReal else 0
  have mm : 0 ≤ mesh m := by unfold mesh; positivity
  have mr : 0 < (m:ℝ) := by exact_mod_cast hm
  have lp := (Real.log_pos one_lt_two).le
  have scale1 : |s| * mesh m ≤ (1:ℕ)*mesh (j+m) := by
    rw [abs_of_pos hs,mul_mesh,Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right hstop mm
  have scale2 : |s⁻¹| * mesh (j+m) ≤ (L:ℝ)*mesh m := by
    rw [abs_of_pos (inv_pos.mpr hs),mul_mesh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rwa [← div_eq_inv_mul,div_le_iff₀ hs]) mm
  have localBound (i : I) : H+(if ε < dyadicBits (X i) m/m then g else 0) ≤
      dyadicBits (Z i) (j+m)*Real.log 2+C := by
    let inst := row_input_prob π s j i.val
    have ax := row_input_abs π hs j i.val hL
    have az := row_conv_support π θ hs j i.val hL hθ
    have affine := (abs_le.mp (affine_mesh_error ((X i) ∗ θ) az s (i.val*mesh j) hs.ne'
      m (j+m) 1 L scale1 scale2)).1
    norm_num only [Nat.cast_one,mul_one,show (2:ℝ)+1=3 by norm_num] at affine
    change -max 3 (2*(L:ℝ)+1) ≤
      dyadicBits (Z i) (j+m)*Real.log 2-dyadicBits ((X i) ∗ θ) m*Real.log 2 at affine
    have base := mul_le_mul_of_nonneg_right (conv_bits_baseline (X i) θ ax hθ m) lp
    by_cases positive : ε < dyadicBits (X i) m/m
    · rw [ite_eq_left positive]
      rcases gain with zero | good
      · dsimp [g,H,C]; rw [zero,zero_mul,zero_mul,add_zero]; linarith
      · have sup : (X i) (Set.Icc 0 (0+ε⁻¹))ᶜ = 0 := ae_iff.mp
          ((row_input_support π hs j i.val hL).mono fun x hx => ⟨hx.1,by simpa using hx.2.trans hdiam⟩)
        have h := (le_div_iff₀ mr).mp (good (X i) inst ⟨0,sup⟩ positive)
        rw [add_mul,div_mul_cancel₀ _ mr.ne'] at h
        have improved := mul_le_mul_of_nonneg_right h lp
        dsimp [g,H,C]
        linarith
    · rw [ite_eq_right positive,add_zero]
      dsimp [H,C]; linarith
  have weighted (i : I) : (w i).toReal*H + part i*g ≤ (w i).toReal*(dyadicBits (Z i) (j+m)*Real.log 2) +
      (w i).toReal*C := by
    have h := mul_le_mul_of_nonneg_left (localBound i) (ENNReal.toReal_nonneg (a := w i))
    by_cases he : ε < dyadicBits (X i) m/m <;> simpa [part,he,mul_add] using h
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ => weighted i
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,sum_real_weights w,one_mul,one_mul] at h
  have mix := stopped_increment π θ hs j m hstop hL hπ hθ
  change (∑ i : I, (w i).toReal*(dyadicBits (Z i) (j+m)*Real.log 2)) ≤ _ at mix
  change H+(∑ i, part i)*g ≤ _+C
  exact h.trans (add_le_add mix (le_refl C))

end
end BanajiYu.Components

#print axioms BanajiYu.Components.stopped_surplus
