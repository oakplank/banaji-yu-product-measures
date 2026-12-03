import DigitPushforward

/-! Regrouping finite prefixes and filling unused letters with the same
reference preserves every separated difference at the macroblock scale. -/
namespace BanajiYu.Signed.Mask
open Finset Prefix TailMass Filter
open scoped Topology BigOperators
noncomputable section
variable {A B : ℕ → Type*}

def index (m N : ℕ) : Fin m × Fin N ≃ Fin (m*N) where
  toFun v := ⟨v.1.val*N+v.2.val, by
    have h := Nat.mul_le_mul_right N v.1.isLt
    rw [Nat.succ_mul] at h
    omega⟩
  invFun := finProdFinEquiv.symm
  left_inv x := by
    apply (finProdFinEquiv : Fin m × Fin N ≃ Fin (m*N)).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by change x.1.val*N+x.2.val = x.2.val+N*x.1.val; ac_rfl)
  right_inv t := by
    apply Fin.ext
    have h := congrArg Fin.val ((finProdFinEquiv : Fin m × Fin N ≃ Fin (m*N)).apply_symm_apply t)
    let v := (finProdFinEquiv : Fin m × Fin N ≃ Fin (m*N)).symm t
    exact (show v.1.val*N+v.2.val = v.2.val+N*v.1.val by ac_rfl).trans h

def flatten {m N : ℕ} (w : (j : Fin m) → Block A N j) (t : Fin (m*N)) : A t :=
  Equiv.piCongrLeft (fun i : Fin (m*N) => A i.val) (index m N) (fun v => w v.1 v.2) t

theorem flatten_at {m N : ℕ} (w : (j : Fin m) → Block A N j) (x : Fin m × Fin N) :
    flatten w (index m N x) = w x.1 x.2 :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

theorem flatten_injective {m N : ℕ} : Function.Injective (flatten (A := A) (m := m) (N := N)) := by
  intro u v h
  funext j i
  exact (flatten_at u (j,i)).symm.trans ((congrFun h (index m N (j,i))).trans (flatten_at v (j,i)))

theorem flatten_value (b : ℝ) (d : (j : ℕ) → A j → ℝ) {N m : ℕ} (w : (j : Fin m) → Block A N j) :
    prefixValue b d (m*N) (flatten w) = prefixValue (b^N) (blockDigit N b d) m w := by
  unfold prefixValue blockDigit
  rw [← (index m N).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [flatten_at]
  change b^(j.val*N+i.val)*_ = (b^N)^j.val*(b^i.val*_)
  rw [pow_add,show b^(j.val*N) = (b^N)^j.val by rw [Nat.mul_comm j.val N,pow_mul],mul_assoc]
  rfl

theorem blocked_gap (N : ℕ) (hp : 0<N) (T D : ℝ) (d : (j : ℕ) → A j → ℝ) (gap : ExponentialGap T D d) :
    ExponentialGap ((N:ℝ)*T) ((N:ℝ)*D) (blockDigit N (Real.exp (-T)) d) := by
  have t : Tendsto (fun m : ℕ => m*N) atTop atTop := tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hp) tendsto_id
  filter_upwards [t.eventually gap] with m h
  intro u v ne
  have z := h (flatten u) (flatten v) (flatten_injective.ne ne)
  change Real.exp (-D*((m*N:ℕ):ℝ)) ≤ |prefixValue (Real.exp (-T)) d (m*N) (flatten u)-prefixValue _ d _ (flatten v)| at z
  have pow : Real.exp (-((N:ℝ)*T)) = Real.exp (-T)^N := by rw [← Real.exp_nat_mul]; congr 1; ring
  change Real.exp (-((N:ℝ)*D)*m) ≤ |prefixValue _ _ m u-prefixValue _ _ m v|
  rw [pow,show -((N:ℝ)*D)*(m:ℝ) = -D*((m*N:ℕ):ℝ) by push_cast; ring]
  simpa only [flatten_value] using z

theorem section_gap (T D : ℝ) (d : (j : ℕ) → A j → ℝ) (f : (j : ℕ) → B j → ℝ)
    (s : (j : ℕ) → B j → A j) (inj : ∀ j,Function.Injective (s j)) (c : ℕ → ℝ)
    (matchDigit : ∀ j w,d j (s j w) = f j w+c j) (h : ExponentialGap T D d) : ExponentialGap T D f := by
  filter_upwards [h] with m hm
  intro u v ne
  let E (w : (j : Fin m) → B j) (j : Fin m) := s j.val (w j)
  have en : Function.Injective E := fun x y eqn => funext fun j => inj j.val (congrFun eqn j)
  let b := Real.exp (-T)
  have eqn (w : (j : Fin m) → B j) :
      prefixValue b d m (E w) = prefixValue b f m w+∑ j : Fin m,b^j.val*c j := by
    unfold prefixValue
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [show d j (E w j) = _ from matchDigit j (w j),mul_add]
  have z := hm (E u) (E v) (en.ne ne)
  change _ ≤ |prefixValue b d m (E u)-prefixValue b d m (E v)| at z
  simpa only [eqn,add_sub_add_right_eq_sub] using z

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.flatten_value
#print axioms BanajiYu.Signed.Mask.blocked_gap
#print axioms BanajiYu.Signed.Mask.section_gap
