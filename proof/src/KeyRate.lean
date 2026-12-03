import WordKeys

/-! The logarithmic cost of all type–residue–bucket classes is sublinear in
the original word length, including for different or overlapping generators. -/
namespace BanajiYu.Signed.Threshold
open Finset Filter
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι] (S : System ι) (q : ℕ)

theorem key_cost_limit (hq : 0<q) :
    Tendsto (fun n : ℕ => Real.log (2*(keyCount S q n:ℝ))/n) atTop (𝓝 0) := by
  classical
  let K := Fintype.card ι
  let D := 2*(q:ℝ)*((K:ℝ)+1)
  have posD : 0<D := by dsimp [D]; positivity
  have pos (n : ℕ) : 0<keyCount S q n := by
    let w : Word ι n := fun _ => Classical.arbitrary ι
    exact card_pos.mpr ⟨_,mem_image_of_mem (key S q) (mem_univ w)⟩
  have bound (n : ℕ) : 2*(keyCount S q n:ℝ) ≤ D*((n:ℝ)+1)^(K+1) := by
    have lo := key_count_le S q hq n
    have h : 2*keyCount S q n ≤ 2*q*(K+1)*(n+1)^(K+1) := by
      apply (Nat.mul_le_mul_left 2 lo).trans
      rw [pow_succ]
      change 2*((n+1)^K*(q*(K*n+1))) ≤ 2*q*(K+1)*((n+1)^K*(n+1))
      have upper : K*n+1 ≤ (K+1)*(n+1) := by nlinarith
      have up := Nat.mul_le_mul_left (2*(n+1)^K*q) upper
      calc
        _ = (2*(n+1)^K*q)*(K*n+1) := by ring
        _ ≤ _ := up
        _ = _ := by ring
    dsimp [D]
    exact_mod_cast h
  have drift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have logs : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp drift
  have up : Tendsto (fun n : ℕ => Real.log D/n + ((K+1:ℕ):ℝ)*(Real.log ((n:ℝ)+1)/n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log D)).add (logs.const_mul ((K+1:ℕ):ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) up
  · exact Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (by
      have h : 1≤(keyCount S q n:ℝ) := by exact_mod_cast pos n
      linarith)) (Nat.cast_nonneg n)
  · filter_upwards [] with n
    have logle := Real.log_le_log (by have := pos n; positivity) (bound n)
    rw [Real.log_mul posD.ne' (by positivity),Real.log_pow] at logle
    simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right logle (Nat.cast_nonneg n)

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.key_cost_limit
