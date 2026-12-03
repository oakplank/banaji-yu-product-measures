import RealRoofs

/-! The real clock compares two completed addresses at the same terminal point.
Their finite difference cancels the common thin translations and final tail. -/
namespace BanajiYu.Signed.RealClock
open Finset Set Prefix
noncomputable section
variable {ι : Type*} {S : System ι} {n : ℕ} (P : State S n)

def sign : ℝ := if P.reflected then -1 else 1
theorem sign_abs : |sign P| = 1 := by unfold sign; split <;> norm_num

variable [Fintype ι] {q : ℕ}

abbrev History := (j : ℕ) → Choice S q (P.rule j)

def chosen (u : History (q := q) P) (j : ℕ) : Aff := full S (P.rule j) (u j).val

def translation (j : ℕ) (w : Choice S q (P.rule j)) : ℝ :=
  sign P * (weight P j / |weight P j|) * thickOffset (S := S) (P.rule j) w.val

theorem signed_amplitude (j : ℕ) (w : Choice S q (P.rule j)) :
    Real.exp (P.age-elapsed P j)*translation P j w =
    sign P * Real.exp (P.age) * (weight P j * thickOffset (S := S) (P.rule j) w.val) := by
  have hn : |weight P j| ≠ 0 := (weight_abs P j).trans_ne (Real.exp_pos _).ne'
  rw [sub_eq_add_neg, Real.exp_add, ← weight_abs, translation]
  field_simp

theorem endpoint_mem (u : History (q := q) P) (r k : ℕ) {x : ℝ} (hx : x ∈ Icc S.lo S.hi) :
    endpoint (chosen P u) r k x ∈ Icc S.lo S.hi := by
  induction k generalizing r with
  | zero => exact hx
  | succ k ih => exact full_mem S _ _ (ih (r+1))

theorem endpoints_separated (margin : S.hi-S.lo+2 ≤ (q : ℝ))
    (u v : History (q := q) P) (r k : ℕ) {x : ℝ} (hx : x ∈ Icc S.lo S.hi)
    (different : ∃ j < k, u (r+j) ≠ v (r+j)) :
    |weight P (r+k)| ≤ |weight P r| *
      |endpoint (chosen P u) r k x - endpoint (chosen P v) r k x| := by
  induction k generalizing r with
  | zero => simp at different
  | succ k ih =>
    by_cases h : u r = v r
    · have rest : ∃ j < k, u (r+1+j) ≠ v (r+1+j) := by
        obtain ⟨j,hj,ne⟩ := different
        cases j with
        | zero => simp [h] at ne
        | succ j => exact ⟨j, by omega, by rwa [show r+1+j = r+j.succ by omega]⟩
      have inner := ih (r+1) rest
      have hs : (chosen P v r).scale = slope S (P.rule r) := full_scale S _
      have eq : chosen P u r = chosen P v r := by unfold chosen; rw [h]
      simp only [endpoint, eq, Aff.eval, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hs]
      rw [show r+(k+1) = r+1+k by omega]
      simpa only [weight_succ P r, abs_mul, mul_assoc] using inner
    · have one := first_difference S margin h (endpoint_mem P u (r+1) k hx) (endpoint_mem P v (r+1) k hx)
      have le := weight_anti P (show r+1 ≤ r+(k+1) by omega)
      change |weight P (r+(k+1))| ≤ |weight P (r+1)| at le
      rw [weight_succ P r, abs_mul] at le
      exact le.trans (mul_le_mul_of_nonneg_left one (abs_nonneg _))

/-- The physical difference cancels common thin translations and the common terminal tail. -/
theorem difference_sum (u v : History (q := q) P) (r k : ℕ) (x : ℝ) :
    weight P r * (endpoint (chosen P u) r k x - endpoint (chosen P v) r k x) =
    ∑ j ∈ range k, weight P (r+j) * (thickOffset (S := S) (P.rule (r+j)) (u (r+j)).val -
      thickOffset (S := S) (P.rule (r+j)) (v (r+j)).val) := by
  induction k generalizing r with
  | zero => simp [endpoint]
  | succ k ih =>
    have hu := full_scale S (u r)
    have hv := full_scale S (v r)
    rw [sum_range_succ']
    simp only [Nat.add_zero, endpoint, Aff.eval, chosen, hu, hv]
    let term := fun t => weight P t * (thickOffset (S := S) (P.rule t) (u t).val -
      thickOffset (S := S) (P.rule t) (v t).val)
    have reindex : (∑ j ∈ range k, term (r+(j+1))) = ∑ j ∈ range k, term (r+1+j) :=
      sum_congr rfl fun j _ => congrArg term (by omega)
    rw [reindex, ← ih (r+1), weight_succ]
    simp only [full, Aff.outer, Aff.eval, thickOffset]
    ring


theorem completion_gap (margin : S.hi-S.lo+2 ≤ (q:ℝ)) (u v : History (q := q) P)
    (t : ℝ) (ht : 0≤t) (different : ∃ j < cut P t,u j ≠ v j) :
    Real.exp (-t) ≤ |sign P * Real.exp P.age * (endpoint (chosen P u) 0 (cut P t) S.lo -
      endpoint (chosen P v) 0 (cut P t) S.lo)| := by
  have sep := endpoints_separated P margin u v 0 (cut P t) ⟨le_rfl,S.hull⟩ (by
    obtain ⟨j,hj,ne⟩ := different
    exact ⟨j,hj,(congrArg (fun a => u a ≠ v a) (Nat.zero_add j)).mpr ne⟩)
  simp only [Nat.zero_add,weight_zero,abs_one,one_mul] at sep
  simp only [abs_mul,sign_abs,one_mul,Real.abs_exp]
  apply le_trans _ (mul_le_mul_of_nonneg_left sep (Real.exp_pos _).le)
  rw [weight_abs,← Real.exp_add,Real.exp_le_exp]
  linarith [(cut_spec P t ht).1]

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.difference_sum
#print axioms BanajiYu.Signed.RealClock.completion_gap
