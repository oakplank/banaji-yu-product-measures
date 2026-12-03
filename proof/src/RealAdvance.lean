import RealEndpoints

/-! At each sampled time the clock retains its residual age and the orientation
of the next original word. Advancing twice gives exactly the same physical state. -/
namespace BanajiYu.Signed.RealClock
open Finset Set
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] {S : System ι} {n : ℕ} (P : State S n)

theorem cut_unique {t : ℝ} {j : ℕ} (lo : elapsed P j ≤ P.age+t)
    (hi : P.age+t < elapsed P (j+1)) : cut P t = j := by
  apply le_antisymm (Nat.find_min' _ hi)
  by_contra! before
  have between := (elapsed_mono P).monotone (Nat.succ_le_of_lt before)
  exact (Nat.find_spec (cut_exists P (P.age+t))).not_ge (between.trans lo)

def advance (t : ℝ) (ht : 0≤t) : State S n where
  rule j := P.rule (cut P t+j)
  age := P.age+t-elapsed P (cut P t)
  age_nonneg := sub_nonneg.mpr (cut_spec P t ht).1
  inside := by
    have next := (cut_spec P t ht).2
    rw [elapsed_succ] at next
    simp only [Nat.add_zero]
    linarith
  reflected := if weight P (cut P t)<0 then !P.reflected else P.reflected

theorem elapsed_advance (t : ℝ) (ht : 0≤t) (j : ℕ) :
    elapsed P (cut P t+j) = elapsed P (cut P t)+elapsed (advance P t ht) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,elapsed_succ,ih,elapsed_succ,add_assoc]
    rfl

theorem weight_advance (t : ℝ) (ht : 0≤t) (j : ℕ) :
    weight P (cut P t+j) = weight P (cut P t)*weight (advance P t ht) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,weight_succ,ih,weight_succ,mul_assoc]
    rfl

theorem cut_add (t u : ℝ) (ht : 0≤t) (hu : 0≤u) :
    cut P (t+u) = cut P t+cut (advance P t ht) u := by
  let Q := advance P t ht
  let j := cut Q u
  have low := (cut_spec Q u hu).1
  have high := (cut_spec Q u hu).2
  change elapsed Q j ≤ P.age+t-elapsed P (cut P t)+u at low
  change P.age+t-elapsed P (cut P t)+u < elapsed Q (j+1) at high
  apply cut_unique
  · rw [elapsed_advance P t ht]
    linarith
  · rw [Nat.add_assoc,elapsed_advance P t ht]
    linarith

theorem sign_advance (t : ℝ) (ht : 0≤t) :
    sign (advance P t ht) = sign P*(weight P (cut P t)/|weight P (cut P t)|) := by
  have hn : weight P (cut P t) ≠ 0 := abs_pos.mp ((Real.exp_pos _).trans_eq (weight_abs P _).symm)
  rcases lt_or_gt_of_ne hn with h|h
  · simp only [sign,advance,ite_eq_left h,abs_of_neg h,div_neg,div_self hn]
    cases P.reflected <;> norm_num
  · simp only [sign,advance,ite_eq_right h.not_gt,abs_of_pos h,div_self hn,mul_one]

theorem sign_level (t : ℝ) (ht : 0≤t) :
    sign (advance P t ht)*Real.exp (advance P t ht).age =
      Real.exp t*(sign P*Real.exp P.age*weight P (cut P t)) := by
  rw [sign_advance]
  change sign P*(weight P (cut P t)/|weight P (cut P t)|)*Real.exp (P.age+t-elapsed P (cut P t)) = _
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,← weight_abs]
  have hn := (weight_abs P (cut P t)).trans_ne (Real.exp_pos _).ne'
  field_simp

omit [Fintype ι] in
theorem state_ext {Q : State S n} (hr : P.rule=Q.rule) (ha : P.age=Q.age) (hs : sign P=sign Q) : P=Q := by
  rcases P with ⟨r,a,ha1,ha2,b⟩
  rcases Q with ⟨s,c,hc1,hc2,d⟩
  dsimp [sign] at hr ha hs
  subst s
  subst c
  cases b <;> cases d <;> first | rfl | norm_num at hs

theorem advance_zero : advance P 0 le_rfl = P := by
  apply state_ext
  · funext j
    simp only [advance,cut_zero,Nat.zero_add]
  · simp only [advance,cut_zero,elapsed_zero,add_zero,sub_zero]
  · simp only [sign_advance,cut_zero,weight_zero,abs_one,div_one,mul_one]

theorem advance_add (t u : ℝ) (ht : 0≤t) (hu : 0≤u) :
    advance P (t+u) (add_nonneg ht hu) = advance (advance P t ht) u hu := by
  let Q := advance P t ht
  let c := cut Q u
  have cc := cut_add P t u ht hu
  apply state_ext
  · funext j
    change P.rule (cut P (t+u)+j) = P.rule (cut P t+(c+j))
    rw [cc,Nat.add_assoc]
  · change P.age+(t+u)-elapsed P (cut P (t+u)) = P.age+t-elapsed P (cut P t)+u-elapsed Q c
    rw [cc,elapsed_advance P t ht]
    ring
  · rw [sign_advance,sign_advance,sign_advance,cc,weight_advance P t ht,abs_mul,mul_div_mul_comm]
    ring

theorem iterate_advance (τ : ℝ) (hτ : 0≤τ) (j : ℕ) :
    (fun Q : State S n => advance Q τ hτ)^[j] P =
      advance P (j*τ) (mul_nonneg (Nat.cast_nonneg j) hτ) := by
  induction j with
  | zero => simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul] using (advance_zero P).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,← advance_add]
    congr 1
    push_cast
    ring

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.cut_add
#print axioms BanajiYu.Signed.RealClock.sign_level
#print axioms BanajiYu.Signed.RealClock.advance_add
#print axioms BanajiYu.Signed.RealClock.iterate_advance
