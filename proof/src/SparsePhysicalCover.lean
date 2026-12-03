import MarkedPeakCover
import ThinFourier

/-! Cover the physical frequencies of an infinite fair-swap law.
The selected signed coefficients can occur in any order. -/
namespace BanajiYu.Signed.Peaks
open Finset MeasureTheory ProbabilityTheory Thin
open scoped BigOperators
noncomputable section

theorem gain_ratio (s : ℕ → ℝ) (pos : ∀ j,0 < s j) (n : ℕ) :
    gain (fun j => s (j+1)/s j) n*s 0=s n := by
  induction n with
  | zero => simp [gain]
  | succ n ih => rw [gain,mul_assoc,ih,div_mul_cancel₀ _ (pos n).ne']

theorem round_mem_box {x L : ℝ} (h : |x| ≤ L) :
    round x ∈ Icc (-⌈L+1⌉) ⌈L+1⌉ := by
  apply mem_Icc.mpr
  have r := abs_le.mp (abs_sub_round x)
  have b := abs_le.mp h
  have c := Int.le_ceil (L+1)
  constructor
  · have : -(⌈L+1⌉:ℝ) ≤ (round x:ℝ) := by linarith
    exact_mod_cast this
  · have : (round x:ℝ) ≤ (⌈L+1⌉:ℝ) := by linarith
    exact_mod_cast this

theorem sparse_physical_cover {c : ℕ → ℝ} (summ : Summable (fun j => |c j|))
    (s : ℕ → ℝ) (pos : ∀ j,0 < s j) (n q r B : ℕ) (M : Finset ℕ) (I : ℕ → ℕ)
    (inj : Set.InjOn I (M:Set ℕ)) (amps : ∀ j ∈ M,|c (I j)| = 2*Real.pi*s j)
    {η L : ℝ} (he : 0 ≤ η) (hu : η ≤ 1/2)
    (small : ∀ j,(1+s (j+1)/s j)*η < 1/2) (hB : ∀ j,s (j+1)/s j+2 ≤ 2*B)
    (miss : (range (n+1) \ M).card ≤ q) (few : 2*(q+r) ≤ n) :
    ∃ F : Finset ℤ,F.card ≤ (Icc (-⌈L+1⌉) ⌈L+1⌉).card*(2^n*(Icc (-(B:ℤ)) B).card^(2*(q+r))) ∧
      ∀ t : ℝ,|s 0*t| ≤ L → Real.cos (η*Real.pi)^(r+1) < ‖charFun (binaryLaw c) t‖ →
        ∃ z ∈ F,|s n*t-z| ≤ 1/2 := by
  classical
  let a := fun j => s (j+1)/s j
  have eqn (j : ℕ) (t : ℝ) : gain a j*(s 0*t)=s j*t := by rw [← mul_assoc,gain_ratio s pos]
  obtain ⟨F,count,cover⟩ := marked_sparse_cover a (fun j => div_nonneg (pos _).le (pos _).le)
    he hu small B hB (Icc (-⌈L+1⌉) ⌈L+1⌉) n q r M miss few
  refine ⟨F,count,?_⟩
  intro t ht peak
  have bound := binary_char_bound summ (M.image I) t
  rw [prod_image inj] at bound
  have same (j : ℕ) (hj : j ∈ M) : |Real.cos (t*(c (I j)/2))| = |Real.cos ((gain a j*(s 0*t))*Real.pi)| := by
    rw [eqn,← Real.cos_abs (t*(c (I j)/2)),← Real.cos_abs (s j*t*Real.pi)]
    rw [abs_mul,abs_div,amps j hj,abs_mul,abs_mul,abs_of_pos (pos j),abs_of_pos Real.pi_pos]
    norm_num
    ring_nf
  have all := peak.trans_le (bound.trans_eq (prod_congr rfl same))
  obtain ⟨z,hz,dist⟩ := cover _ (round_mem_box ht) all
  exact ⟨z,hz,by rwa [eqn] at dist⟩

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.sparse_physical_cover
