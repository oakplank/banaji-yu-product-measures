import TickMatrix

/-! A common multiple of twice every rule duration gives a positive route in
one sampled stride between all fresh positive states. Reflections cancel
over two repetitions of the retiring rule. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory Markov
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] [DecidableEq R]

def freshSlot {L : R → ℕ} (hp : ∀ r,0 < L r) (r : R) (sign : Bool) : Slot L := ⟨r,⟨0,hp r⟩,sign⟩

omit [DecidableEq R] in
private lemma onward (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (r : R) (i : ℕ)
    (hi : i+1 < L r) (sign : Bool) :
    matrix Q L flip ⟨r,⟨i,by omega⟩,sign⟩ ⟨r,⟨i+1,hi⟩,sign⟩ = 1 := by
  simp [matrix,step,embed,Measure.real,hi]

omit [DecidableEq R] in
private lemma renew (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool)
    (r t : R) (sign : Bool) :
    matrix Q L flip ⟨r,⟨L r-1,by have := hp r; omega⟩,sign⟩
      (freshSlot hp t (sign ^^ flip r)) = (Q t).toReal := by
  classical
  have last : ¬ L r-1+1 < L r := by omega
  simp [matrix,step,embed,freshSlot,Measure.real,last,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Pi.single_apply]

private lemma within_rule (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (r : R)
    (sign : Bool) (i : ℕ) (hi : i < L r) :
    0 < iterate (matrix Q L flip) i (freshSlot hp r sign) ⟨r,⟨i,hi⟩,sign⟩ := by
  classical
  induction i with
  | zero => simp [iterate,freshSlot]
  | succ i ih =>
    have prev := ih (by omega)
    apply iterate_pos_add (matrix Q L flip) (fun _ _ => measureReal_nonneg) prev
    simpa [iterate] using (show 0 < matrix Q L flip ⟨r,⟨i,by omega⟩,sign⟩
      ⟨r,⟨i+1,hi⟩,sign⟩ by rw [onward]; norm_num)

theorem positive_renewal (Q : PMF R) (positive : ∀ r,0 < Q r) (L : R → ℕ) (hp : ∀ r,0 < L r)
    (flip : R → Bool) (r t : R) (sign : Bool) :
    0 < iterate (matrix Q L flip) (L r) (freshSlot hp r sign) (freshSlot hp t (sign ^^ flip r)) := by
  have inside := within_rule Q L hp flip r sign (L r-1) (by have := hp r; omega)
  have end' := renew Q L hp flip r t sign
  have p := (ENNReal.toReal_pos (positive t).ne' (Q.apply_ne_top t))
  have finish : 0 < iterate (matrix Q L flip) 1 ⟨r,⟨L r-1,by have := hp r; omega⟩,sign⟩
      (freshSlot hp t (sign ^^ flip r)) := by simpa [iterate,end'] using p
  have both := iterate_pos_add (matrix Q L flip) (fun _ _ => measureReal_nonneg) inside finish
  simpa only [Nat.sub_add_cancel (hp r)] using both

theorem fresh_stride (Q : PMF R) (positive : ∀ r,0 < Q r) (L : R → ℕ) (hp : ∀ r,0 < L r)
    (flip : R → Bool) (p : ℕ) (pp : 0 < p) (covers : ∀ r,2*L r ∣ p) (r t : R) (sign : Bool) :
    0 < iterate (matrix Q L flip) p (freshSlot hp r sign) (freshSlot hp t sign) := by
  let K := matrix Q L flip
  have hn (u v) : 0 ≤ K u v := measureReal_nonneg
  have even (v) : 0 < iterate K (2*L r) (freshSlot hp r sign) (freshSlot hp v sign) := by
    have both := iterate_pos_add K hn (positive_renewal Q positive L hp flip r r sign)
      (positive_renewal Q positive L hp flip r v (sign ^^ flip r))
    simpa only [two_mul,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using both
  obtain ⟨m,hm⟩ := covers r
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by intro z; simp [z] at hm; omega)
  have loops (k) : 0 < iterate K ((2*L r)*k) (freshSlot hp r sign) (freshSlot hp r sign) := by
    induction k with
    | zero => simp [iterate]
    | succ j ih => rw [Nat.mul_succ]; exact iterate_pos_add K hn ih (even r)
  rw [hm,ha,Nat.mul_succ]
  exact iterate_pos_add K hn (loops a) (even t)

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.positive_renewal
#print axioms BanajiYu.Signed.Tick.fresh_stride
