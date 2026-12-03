import SparseChunkMeans

/-! Index one raw word in each complete chunk after a physical cut.
The reverse index is injective on the counted window. -/
namespace BanajiYu.Signed.Peaks
open Finset
open scoped BigOperators
noncomputable section
variable {R : Type*}

def anchor (w : ℕ → R) (v : R) {h : ℕ} (hp : 0 < h) (j : ℕ) : Fin h := by
  classical
  exact if hit : ∃ i : Fin h,w (j*h+i.val)=v then Classical.choose hit else ⟨0,hp⟩

def markSet (w : ℕ → R) (v : R) (h start L : ℕ) : Finset ℕ := by
  classical
  exact (range (L+1)).filter fun j => ∃ i : Fin h,w ((start+(L-j))*h+i.val)=v

theorem mark_value (w : ℕ → R) (v : R) {h : ℕ} (hp : 0<h) (start L j : ℕ) (hj : j∈markSet w v h start L) :
    w ((start+(L-j))*h+(anchor w v hp (start+(L-j))).val)=v := by
  classical
  obtain ⟨_,hit⟩ := mem_filter.mp hj
  simp only [anchor,dite_eq_left hit]
  exact Classical.choose_spec hit

theorem missing_count (w : ℕ → R) (v : R) (h start L : ℕ) :
    (((range (L+1) \ markSet w v h start L).card : ℕ):ℝ)=
      ∑ j ∈ range (L+1),emptyPay v h (fun i => w ((start+j)*h+i.val)) := by
  classical
  let T := range (L+1)
  let empty := fun j => ∀ i : Fin h,w ((start+j)*h+i.val) ≠ v
  have eqn : T \ markSet w v h start L = T.filter fun j => empty (L-j) := by
    ext j
    simp only [T,markSet,empty,mem_sdiff,mem_filter,not_and,not_exists]
    tauto
  change (((T \ _).card : ℕ):ℝ)=_
  rw [eqn,← sum_boole]
  change (∑ j ∈ range (L+1),if empty (L-j) then (1:ℝ) else 0)=_
  simpa only [Nat.add_sub_cancel,emptyPay,empty] using sum_range_reflect (fun j => if empty j then (1:ℝ) else 0) (L+1)

def chunkIndex (h cut start : ℕ) (z : ℕ → Fin h) (j : ℕ) := (start+j)*h+(z (start+j)).val-cut

theorem chunk_bounds {h cut start : ℕ} (z : ℕ → Fin h) (hcut : cut ≤ start*h) (j : ℕ) :
    j*h ≤ chunkIndex h cut start z j ∧
    chunkIndex h cut start z j < chunkIndex h cut start z (j+1) ∧
    chunkIndex h cut start z (j+1) ≤ chunkIndex h cut start z j+2*h := by
  have h0 := (z (start+j)).isLt
  have h1 := (z (start+(j+1))).isLt
  simp only [chunkIndex,Nat.add_mul,Nat.succ_mul]
  omega

theorem reverse_indices {h cut start : ℕ} (z : ℕ → Fin h) (hcut : cut ≤ start*h) (L : ℕ) :
    let b := chunkIndex h cut start z
    Set.InjOn (fun j => b (L-j)) (range (L+1):Set ℕ) ∧
      ∀ j,b (L-(j+1)) ≤ b (L-j) ∧ b (L-j) ≤ b (L-(j+1))+2*h := by
  let b := chunkIndex h cut start z
  have strict : StrictMono b := strictMono_nat_of_lt_succ (fun j => (chunk_bounds z hcut j).2.1)
  constructor
  · intro i hi j hj e
    have eqn := strict.injective e
    have h1 := mem_range.mp hi
    have h2 := mem_range.mp hj
    omega
  · intro j
    by_cases hj : j < L
    · have eqn : L-j=(L-(j+1))+1 := by omega
      rw [eqn]
      exact ⟨(chunk_bounds z hcut _).2.1.le,(chunk_bounds z hcut _).2.2⟩
    · simp [Nat.sub_eq_zero_of_le (by omega : L≤j),Nat.sub_eq_zero_of_le (by omega : L≤j+1)]

theorem align_cut (cut : ℕ) {h : ℕ} (hp : 0 < h) : cut ≤ (cut/h+1)*h ∧ (cut/h+1)*h ≤ cut+h := by
  have eqn := Nat.div_add_mod cut h
  have lt := Nat.mod_lt cut hp
  rw [Nat.mul_comm h] at eqn
  rw [Nat.succ_mul]
  omega

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.missing_count
#print axioms BanajiYu.Signed.Peaks.reverse_indices
