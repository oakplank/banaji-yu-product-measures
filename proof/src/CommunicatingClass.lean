import MarkovExtraction
import Mathlib.Logic.Relation

/-! A finite stationary chain gives no mass flow into a closed set. The
reachable class of any hub with positive stationary weights is therefore
a communicating class. A self-loop permits common-length mixing buffers. -/
namespace BanajiYu.Signed.Markov
open Finset Relation
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (K : S → S → ℝ)

def Reach (s t : S) := ReflTransGen (fun u v => 0 < K u v) s t

theorem no_incoming (rho : S → ℝ) (positive : ∀ s,0 < rho s) (hn : ∀ s t,0 ≤ K s t)
    (rows : ∀ s,∑ t,K s t = 1) (stationary : ∀ t,(∑ s,rho s*K s t) = rho t)
    (A : Finset S) (closed : ∀ u ∈ A, ∀ v,0 < K u v → v ∈ A) :
    ∀ u ∉ A, ∀ v ∈ A, K u v = 0 := by
  classical
  let f := fun u => rho u * ∑ v ∈ A,K u v
  have inside (u) (hu : u ∈ A) : f u = rho u := by
    have eqn : (∑ v ∈ A,K u v) = ∑ v,K u v := sum_subset (subset_univ _) fun v _ hv =>
      le_antisymm (le_of_not_gt (fun h => hv (closed u hu v h))) (hn u v)
    dsimp [f]
    rw [eqn,rows,mul_one]
  have flow : (∑ u,f u) = ∑ t ∈ A,rho t := by
    simp only [f,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => stationary t
  let B := univ.filter (fun s => s ∉ A)
  have part := sum_filter_add_sum_filter_not univ (fun s => s ∈ A) f
  have eqA : univ.filter (fun s => s ∈ A) = A := by ext; simp
  rw [eqA,flow,sum_congr rfl inside] at part
  have zero : (∑ u ∈ B,f u) = 0 := by dsimp [B]; linarith
  have pos (u) : 0 ≤ f u := mul_nonneg (positive u).le (sum_nonneg fun v _ => hn u v)
  intro u hu v hv
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp zero u (by simp [B,hu])
  have hz := (mul_eq_zero.mp h0).resolve_left (positive u).ne'
  exact (sum_eq_zero_iff_of_nonneg (fun t _ => hn u t)).mp hz v hv

theorem return_to_hub (rho : S → ℝ) (positive : ∀ s,0 < rho s) (hn : ∀ s t,0 ≤ K s t)
    (rows : ∀ s,∑ t,K s t = 1) (stat : ∀ t,(∑ s,rho s*K s t) = rho t)
    {s t : S} (path : Reach K s t) : Reach K t s := by
  classical
  let A := univ.filter (Reach K t)
  have closed (u) (hu : u ∈ A) (v) (p : 0<K u v) : v ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(show Reach K t u from (mem_filter.mp hu).2).tail p⟩
  have no := no_incoming K rho positive hn rows stat A closed
  have back (u v) (p : Reach K u v) : v ∈ A → u ∈ A := by
    induction p with
    | refl => exact id
    | tail _ edge ih =>
      intro h
      apply ih
      by_contra hu
      exact edge.ne' (no _ hu _ h)
  exact (mem_filter.mp (back _ _ path (mem_filter.mpr ⟨mem_univ _,ReflTransGen.refl⟩))).2

theorem iterate_nonnegative (h : ∀ s t,0 ≤ K s t) (n : ℕ) (s t : S) : 0 ≤ iterate K n s t := by
  induction n generalizing s t with
  | zero => simp [iterate]; split <;> norm_num
  | succ n ih => exact sum_nonneg fun u _ => mul_nonneg (ih s u) (h u t)

theorem iterate_add (m n : ℕ) (s t : S) : iterate K (m+n) s t =
    ∑ u, iterate K m s u * iterate K n u t := by
  classical
  induction n generalizing t with
  | zero => simp [iterate]
  | succ n ih =>
    change (∑ v,iterate K (m+n) s v*K v t) = ∑ u,iterate K m s u*(∑ v,iterate K n u v*K v t)
    simp only [ih,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]

theorem iterate_pos_add (hn : ∀ s t,0 ≤ K s t) {m n : ℕ} {s u t : S}
    (p : 0 < iterate K m s u) (q : 0 < iterate K n u t) : 0 < iterate K (m+n) s t := by
  rw [iterate_add]
  exact (mul_pos p q).trans_le (single_le_sum (s := univ) (f := fun v => iterate K m s v*iterate K n v t)
    (fun v _ => mul_nonneg (iterate_nonnegative K hn m s v) (iterate_nonnegative K hn n v t)) (mem_univ u))

theorem positive_length_of_reach (hn : ∀ s t,0 ≤ K s t) {s t : S} (p : Reach K s t) :
    ∃ n : ℕ, 0 < iterate K n s t := by
  induction p with
  | refl => exact ⟨0,by simp [iterate]⟩
  | tail _ edge ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,iterate_pos_add K hn p (by simpa [iterate] using edge)⟩

/-- A single time works for every ordered pair in the reachable class. -/
theorem common_buffer (rho : S → ℝ) (positive : ∀ s,0 < rho s) (hn : ∀ s t,0 ≤ K s t)
    (rows : ∀ s,∑ t,K s t = 1) (stat : ∀ t,(∑ s,rho s*K s t) = rho t)
    (h : S) (loop : 0<K h h) :
    ∃ n : ℕ, ∀ s, Reach K h s → ∀ t, Reach K h t → 0 < iterate K n s t := by
  classical
  let C := {s : S // Reach K h s}
  have go (s : C) := positive_length_of_reach K hn s.2
  have back (s : C) := positive_length_of_reach K hn (return_to_hub K rho positive hn rows stat s.2)
  choose homeward hto using back
  choose away haway using go
  let N := (∑ s : C,homeward s)+(∑ s : C,away s)
  have stay (m) : 0 < iterate K m h h := by
    induction m with
    | zero => simp [iterate]
    | succ n ih => exact iterate_pos_add K hn ih (by simpa [iterate] using loop)
  refine ⟨N,?_⟩
  intro s hs t ht
  let a : C := ⟨s,hs⟩
  let b : C := ⟨t,ht⟩
  have sa : homeward a ≤ ∑ s : C,homeward s := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
  have sb : away b ≤ ∑ s : C,away s := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
  have eqn : homeward a+(N-homeward a-away b)+away b = N := by dsimp [N]; omega
  rw [← eqn]
  exact iterate_pos_add K hn (iterate_pos_add K hn (hto a) (stay _)) (haway b)

theorem iterate_rows {S : Type*} [Fintype S] [DecidableEq S] (K : S → S → ℝ)
    (rows : ∀ s,∑ t,K s t=1) (k : ℕ) (s : S) : (∑ t,iterate K k s t)=1 := by
  classical
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    simp only [iterate]
    rw [sum_comm]
    simp only [← mul_sum,rows,mul_one,ih]

theorem iterate_preserves {S : Type*} [Fintype S] [DecidableEq S] (K : S → S → ℝ) (rho : S → ℝ)
    (stat : ∀ t,(∑ s,rho s*K s t)=rho t) (k : ℕ) (t : S) : (∑ s,rho s*iterate K k s t)=rho t := by
  classical
  induction k generalizing t with
  | zero => simp [iterate]
  | succ k ih =>
    simp only [iterate,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,ih,stat]


end
end BanajiYu.Signed.Markov

#print axioms BanajiYu.Signed.Markov.no_incoming
#print axioms BanajiYu.Signed.Markov.return_to_hub
#print axioms BanajiYu.Signed.Markov.iterate_nonnegative
#print axioms BanajiYu.Signed.Markov.iterate_add
#print axioms BanajiYu.Signed.Markov.positive_length_of_reach
#print axioms BanajiYu.Signed.Markov.common_buffer
#print axioms BanajiYu.Signed.Markov.iterate_pos_add
#print axioms BanajiYu.Signed.Markov.iterate_rows
#print axioms BanajiYu.Signed.Markov.iterate_preserves
