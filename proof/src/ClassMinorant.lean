import CommunicatingClass
import Mathlib.Analysis.SpecificLimits.Basic

/-! Condition the original stationary weights on the reachable class. Its
stochastic transitions have a buffer that dominates any prescribed fraction
below one of these exact conditional weights. -/
namespace BanajiYu.Signed.Markov
open Finset Relation
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (K : S → S → ℝ) (h : S)

def classSet : Finset S := by classical exact univ.filter (Reach K h)
def inside (x y : classSet K h) := K x.val y.val
def classWeight (rho : S → ℝ) (x : classSet K h) := rho x.val/(∑ t ∈ classSet K h,rho t)

omit [DecidableEq S] in
private lemma mem_class (s : S) : s ∈ classSet K h ↔ Reach K h s := by classical simp [classSet]

omit [DecidableEq S] in
private lemma closed (s : S) (hs : s ∈ classSet K h) (t : S) (p : 0<K s t) : t ∈ classSet K h :=
  (mem_class K h t).mpr (((mem_class K h s).mp hs).tail p)

omit [DecidableEq S] in
private lemma outward_zero (nn : ∀ s t,0 ≤ K s t) (s : S) (hs : s ∈ classSet K h) (t : S)
    (ht : t ∉ classSet K h) : K s t=0 := le_antisymm (le_of_not_gt fun p => ht (closed K h s hs t p)) (nn s t)

omit [DecidableEq S] in
theorem class_rows (nn : ∀ s t,0 ≤ K s t) (rows : ∀ s,∑ t,K s t=1) (s : classSet K h) :
    (∑ t,inside K h s t) = 1 := by
  classical
  unfold inside
  rw [sum_coe_sort]
  exact (sum_subset (subset_univ _) (fun v _ hv => outward_zero K h nn s s.2 v hv)).trans (rows s)

omit [DecidableEq S] in
private lemma normalizer_pos (rho : S → ℝ) (pos : ∀ s,0 < rho s) :
    0 < ∑ t ∈ classSet K h,rho t :=
  (pos h).trans_le (single_le_sum (fun t _ => (pos t).le) ((mem_class K h h).mpr ReflTransGen.refl))

omit [DecidableEq S] in
theorem class_normalized (rho : S → ℝ) (pos : ∀ s,0<rho s) :
    (∑ t,classWeight K h rho t) = 1 := by
  unfold classWeight
  rw [← sum_div,sum_coe_sort (classSet K h) rho,div_self (normalizer_pos K h rho pos).ne']

theorem class_stationary (rho : S → ℝ) (pos : ∀ s,0<rho s) (nn : ∀ s t,0≤K s t)
    (rows : ∀ s,∑ t,K s t=1) (stat : ∀ t,(∑ s,rho s*K s t)=rho t) (t : classSet K h) :
    (∑ s,classWeight K h rho s * inside K h s t) = classWeight K h rho t := by
  classical
  have no := no_incoming K rho pos nn rows stat (classSet K h) (closed K h)
  have eqn : (∑ s ∈ classSet K h,rho s*K s t) = ∑ s,rho s*K s t :=
    sum_subset (subset_univ _) fun s _ hs => by rw [no s hs t t.2,mul_zero]
  simp only [classWeight,inside,div_mul_eq_mul_div,← sum_div]
  rw [sum_coe_sort (classSet K h) (fun s => rho s*K s t),eqn,stat]

theorem outside_class_zero (nn : ∀ s t,0 ≤ K s t) (s : classSet K h) (n : ℕ) (t : S) (ht : t ∉ classSet K h) :
    iterate K n s t = 0 := by
  induction n generalizing t with
  | zero =>
    have ne : s.val ≠ t := fun he => ht (he ▸ s.2)
    simp [iterate,ne]
  | succ n ih =>
    apply sum_eq_zero
    intro u _
    by_cases hu : u ∈ classSet K h
    · rw [outward_zero K h nn u hu t ht,mul_zero]
    · rw [ih u hu,zero_mul]

theorem class_iterate (nn : ∀ s t,0 ≤ K s t) (n : ℕ) (s t : classSet K h) :
    iterate (inside K h) n s t = iterate K n s.val t.val := by
  classical
  induction n generalizing t with
  | zero =>
    by_cases e : s=t
    · simp [e,iterate]
    · have ne : s.val ≠ t.val := fun h => e (Subtype.ext h)
      simp [iterate,e,ne]
  | succ n ih =>
    simp only [iterate,ih,inside]
    rw [sum_coe_sort (classSet K h) (fun u => iterate K n s u*K u t)]
    exact sum_subset (subset_univ _) fun u _ hu => by rw [outside_class_zero K h nn s n u hu,zero_mul]

private lemma iterated_power (K' : S → S → ℝ) (n k : ℕ) (s t : S) :
    iterate (iterate K' n) k s t = iterate K' (k*n) s t := by
  induction k generalizing t with
  | zero => simp [iterate]
  | succ k ih =>
    rw [Nat.succ_mul,iterate_add K' (k*n) n s t]
    change (∑ u,iterate (iterate K' n) k s u*iterate K' n u t) = _
    simp_rw [ih]

theorem buffered_class_weight (rho : S → ℝ) (pos : ∀ s,0<rho s) (nn : ∀ s t,0≤K s t)
    (rows : ∀ s,∑ t,K s t=1) (stat : ∀ t,(∑ s,rho s*K s t)=rho t) (loop : 0<K h h)
    {ε : ℝ} (he : 0<ε) : ∃ n : ℕ, ∀ s t : classSet K h,
      (1-ε)*classWeight K h rho t ≤ iterate (inside K h) n s t := by
  classical
  let C := classSet K h
  let ρ := classWeight K h rho
  let A := inside K h
  have cp (t : C) : 0 < ρ t := div_pos (pos _) (normalizer_pos K h rho pos)
  have mass := class_normalized K h rho pos
  have cap (t : C) : ρ t ≤ 1 := (single_le_sum (s := univ) (f := ρ) (fun v _ => (cp v).le) (mem_univ t)).trans_eq mass
  obtain ⟨N,allN⟩ := common_buffer K rho pos nn rows stat h loop
  let S0 := iterate A N
  have P0 (s t : C) : 0 < S0 s t := by
    rw [show S0 s t = _ from class_iterate K h nn N s t]
    exact allN s ((mem_class K h _).mp s.2) t ((mem_class K h _).mp t.2)
  let inst : Nonempty C := ⟨⟨h,(mem_class K h h).mpr ReflTransGen.refl⟩⟩
  obtain ⟨v,_,mv⟩ := exists_min_image (univ : Finset (C × C)) (fun u => S0 u.1 u.2) univ_nonempty
  let a := min 1 (S0 v.1 v.2)
  have ha : 0 < a := lt_min zero_lt_one (P0 _ _)
  have minor (s t : C) : a*ρ t ≤ S0 s t :=
    (mul_le_of_le_one_right ha.le (cap t)).trans ((min_le_right _ _).trans (mv (s,t) (mem_univ _)))
  obtain ⟨m,hd⟩ := exists_pow_lt_of_lt_one he (show 1-a < 1 by linarith)
  have dom := amplified_minorant (a := a) S0 ρ
    (iterate_rows A (class_rows K h nn rows) N) mass
    (iterate_preserves A ρ (class_stationary K h rho pos nn rows stat) N) minor m
  refine ⟨m*N,fun s t => ?_⟩
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hd.le 1) (cp t).le).trans
    ((dom s t).trans_eq (iterated_power A N m s t))

end
end BanajiYu.Signed.Markov

#print axioms BanajiYu.Signed.Markov.class_rows
#print axioms BanajiYu.Signed.Markov.class_normalized
#print axioms BanajiYu.Signed.Markov.class_stationary
#print axioms BanajiYu.Signed.Markov.class_iterate
#print axioms BanajiYu.Signed.Markov.buffered_class_weight
#print axioms BanajiYu.Signed.Markov.outside_class_zero
