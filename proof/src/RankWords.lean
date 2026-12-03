import RankInformation
import OriginalWordLaw

/-! Apply the finite rank estimate to the original weighted word law. The
entropy charged to rank depends on the number of types, residues and buckets. -/
namespace BanajiYu.Signed.Threshold
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) (q : ℕ) {n : ℕ}

def typeCell (w : Word ι n) := (kind w,Signed.cell S w)
def keyCount (n : ℕ) : ℕ := by
  classical
  exact (univ.image (key S q (n := n))).card

theorem cell_count (w : Word ι n) : multiplicity (typeCell S (n := n)) (typeCell S w) = (cellWords S w).card := by
  classical
  unfold multiplicity typeCell cellWords
  congr 1
  ext a
  simp only [mem_filter,Prod.mk.injEq]

theorem label_count (t : Word ι 2) (w : Word ι n) : multiplicity (fun z : Word ι n => (key S q z,rank S z))
    (key S q w,rank S w) = Fintype.card (Choice S q (⟨t,w⟩ : Rule ι n)) := by
  classical
  change _ = Fintype.card {a : Word ι n // label S q a = label S q w}
  rw [Fintype.card_subtype]
  unfold multiplicity
  congr 1
  ext a
  simp only [mem_filter,mem_univ,true_and,key,label,Prod.mk.injEq,Label.mk.injEq,and_assoc]

theorem original_rank_entropy (p : PMF ι) (t : Word ι 2) (n : ℕ) :
    nats ((iidWord p n).map (typeCell S)) ≤
      (∑ w : Word ι n,(iidWord p n w).toReal*Real.log (Fintype.card (Choice S q (⟨t,w⟩ : Rule ι n))))+
        Real.log (2*(keyCount S q n:ℝ)) := by
  classical
  let f := typeCell S (n := n)
  let g := key S q (n := n)
  let m := fun w : Word ι n => (cellWords S w).card
  let M := fun z : Multiset ι × ℤ × ℕ => 2^z.2.2
  have pos (w : Word ι n) : 0<M (g w) := pow_pos (by decide) _
  have lo (w : Word ι n) : M (g w) ≤ m w :=
    Nat.log2_self_le (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (rank_lt S w)))
  have hi (w : Word ι n) : rank S w < 2*M (g w) := by
    have h := @Nat.lt_log2_self (m w)
    rw [pow_succ,Nat.mul_comm] at h
    exact (rank_lt S w).trans h
  have cost := rank_cost g (rank S) m M pos lo hi
  have ex := (iidWord p n).support_nonempty
  obtain ⟨w₀,_⟩ := ex
  have cnt : 0<keyCount S q n := card_pos.mpr ⟨g w₀,mem_image_of_mem g (mem_univ w₀)⟩
  apply entropy_count_budget (iidWord p n) f (fun u v eqn => iidWord_eq_of_type p (congrArg Prod.fst eqn))
    (fun w => Fintype.card (Choice S q (⟨t,w⟩ : Rule ι n))) (fun _ => Fintype.card_pos) _ (by positivity)
  simpa only [f,m,g,cell_count,← label_count S q t,keyCount] using cost

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.original_rank_entropy
