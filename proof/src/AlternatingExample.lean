import FineEntropyLimit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! A closed all-depth control. Phase 0 has four equally likely projected digits
0,1,2,3 and phase 1 has two, 0,1. The phase alternates deterministically.
Both paths have the same limit. The stationary environment weights them equally. -/

open Filter Finset
open scoped Topology BigOperators

namespace BanajiYu.Prefix.Example

noncomputable section

def extra (phase j : ℕ) : ℕ := if (phase + j) % 2 = 0 then 3 else 1
abbrev Digit (phase j : ℕ) := Fin (extra phase j + 1)

def digit (phase j : ℕ) (a : Digit phase j) : ℝ := (a.val : ℝ)
def weight (phase j : ℕ) := PMF.uniformOfFintype (Digit phase j)

private def digit8 {phase j : ℕ} (a : Digit phase j) : Fin 8 :=
  ⟨a.val, by have h := a.isLt; unfold extra at h; split at h <;> omega⟩

private def code {phase m : ℕ} (w : (j : Fin m) → Digit phase j) : Fin (8 ^ m) :=
  finFunctionFinEquiv (fun i : Fin m => digit8 (w i.rev))

private theorem code_inj {phase m : ℕ} : Function.Injective (@code phase m) := by
  intro u v h
  have he := finFunctionFinEquiv.injective h
  funext j
  obtain ⟨i, rfl⟩ := Fin.rev_involutive.surjective j
  exact Fin.ext (congrArg (fun x : Fin 8 => x.val) (congrFun he i))

private theorem value_scaled {phase m : ℕ} (w : (j : Fin m) → Digit phase j) :
    (8 : ℝ) ^ (m - 1) * prefixValue (8 : ℝ)⁻¹ (digit phase) m w = ((code w).val : ℝ) := by
  let term (i : Fin m) : ℝ := (w i.rev).val * (8 : ℝ) ^ i.val
  have rhs : ((code w).val : ℝ) = ∑ i, term i := by
    rw [code, finFunctionFinEquiv_apply, Nat.cast_sum]
    simp [term, digit8]
  rw [rhs, ← Equiv.sum_comp Fin.revPerm term, prefixValue, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  change (8 : ℝ) ^ (m - 1) * ((8 : ℝ)⁻¹ ^ i.val * (w i).val) = term i.rev
  have hw : ((w i.rev.rev).val : ℝ) = ((w i).val : ℝ) :=
    congrArg (fun l : Fin m => ((w l).val : ℝ)) (Fin.rev_rev i)
  simp only [term, hw, Fin.val_rev, inv_pow, ← mul_assoc]
  rw [← pow_sub₀ _ (by norm_num : (8 : ℝ) ≠ 0) (show i.val ≤ m - 1 by omega),
    show m - 1 - i.val = m - (i.val + 1) by omega]
  ring

theorem alternating_gap (phase : Fin 2) :
    ExponentialGap (Real.log 8) (Real.log 8) (digit phase) := by
  apply Eventually.of_forall
  intro m u v hne
  have hne' : ((code u).val : ℤ) - ((code v).val : ℤ) ≠ 0 := by
    intro h
    apply hne
    apply code_inj
    exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp h))
  have unitGap : (1 : ℝ) ≤ |((code u).val : ℝ) - ((code v).val : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne'
  rw [← value_scaled u, ← value_scaled v, ← mul_sub, abs_mul, abs_of_pos (by positivity)] at unitGap
  have hb : Real.exp (-Real.log 8) = (8 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
  rw [mul_comm (-Real.log 8), Real.exp_nat_mul, hb, inv_pow, ← one_div, div_le_iff₀' (by positivity)]
  exact unitGap.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (8 : ℝ)) (Nat.sub_le m 1)) (abs_nonneg _))

private theorem two_entropies (phase j : ℕ) :
    nats (weight phase j) + nats (weight phase (j + 1)) = Real.log 8 := by
  unfold weight
  rw [nats_uniform (Digit phase j), nats_uniform (Digit phase (j + 1))]
  have hc (r : ℕ) : Fintype.card (Digit phase r) = extra phase r + 1 := Fintype.card_fin _
  rw [hc, hc]
  unfold extra
  have h8 : Real.log (8 : ℝ) = Real.log 4 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  by_cases he : (phase + j) % 2 = 0
  · rw [ite_eq_left he, ite_eq_right (show (phase + (j + 1)) % 2 ≠ 0 by omega)]
    norm_num [h8]
  · rw [ite_eq_right he, ite_eq_left (show (phase + (j + 1)) % 2 = 0 by omega)]
    norm_num [h8, add_comm]

private theorem alternating_mean (phase : ℕ) :
    Tendsto (fun m : ℕ => (∑ j ∈ range m, nats (weight phase j)) / m) atTop
      (𝓝 (Real.log 8 / 2)) := by
  let S (m : ℕ) := ∑ j ∈ range m, nats (weight phase j)
  let J := Real.log 8 / 2
  let K := |S 1 - J|
  have bound (n : ℕ) : |S n - (n : ℝ) * J| ≤ K := by
    induction n using Nat.twoStepInduction with
    | zero => simpa only [S, range_zero, sum_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
                  using (show 0 ≤ K from abs_nonneg _)
    | one => simp [K]
    | more n ih _ =>
      have h : S (n + 2) - ↑(n + 2) * J = S n - (n : ℝ) * J := by
        simp only [S, sum_range_succ, Nat.cast_add, Nat.cast_ofNat]
        dsimp [J]
        linarith [two_entropies phase n]
      simpa only [h] using ih
  have z := tendsto_const_div_atTop_nhds_zero_nat K
  have lo : Tendsto (fun n : ℕ => J - K / n) atTop (𝓝 J) := by
    simpa using (tendsto_const_nhds (x := J)).sub z
  have hi : Tendsto (fun n : ℕ => J + K / n) atTop (𝓝 J) := by
    simpa using (tendsto_const_nhds (x := J)).add z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ h, sub_mul, div_mul_cancel₀ _ h.ne']
    change _ ≤ S n
    linarith [(abs_le.mp (bound n)).1]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
    change S n ≤ _
    linarith [(abs_le.mp (bound n)).2]

/-- At every initial phase of the stationary alternating example the limit is
one half. This theorem takes no separation or convergence assumption. -/
theorem alternating_fine_limit (phase : Fin 2) :
    Tendsto (fun n : ℕ => fineBits 16 (Real.log 8) 1 (digit phase) (weight phase) n / n)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hT : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hq : Real.log 8 / Real.log 8 < ((1 + 1 : ℕ) : ℝ) := by norm_num [hT.ne']
  have h := fine_entropy_limit (by norm_num : (1 : ℝ) ≤ 16) hT 1 hq _ _
    (alternating_gap phase) (alternating_mean phase)
  rwa [show Real.log 8 / 2 / Real.log 8 = 1 / 2 by field_simp] at h

end
end BanajiYu.Prefix.Example

#print axioms BanajiYu.Prefix.Example.alternating_gap
#print axioms BanajiYu.Prefix.Example.alternating_fine_limit
