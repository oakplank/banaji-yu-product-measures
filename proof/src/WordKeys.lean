import RankWords

/-! Count original types by their individual symbol counts. Residue has q
values and multiplicity bucket grows at most linearly with word length. -/
namespace BanajiYu.Signed.Threshold
open Finset
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) (q : ℕ) (hq : 0<q) (n : ℕ)

theorem bucket_le (w : Word ι n) : (cellWords S w).card.log2 ≤ Fintype.card ι*n := by
  classical
  let K := Fintype.card ι
  have pos : 0 < (cellWords S w).card := card_pos.mpr ⟨w,by simp [cellWords]⟩
  have count : (cellWords S w).card ≤ K^n := by
    simpa only [Fintype.card_fun,Fintype.card_fin,K] using card_le_univ (cellWords S w)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply (Nat.log2_self_le pos.ne').trans (count.trans _)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n

include hq in
theorem key_count_le : keyCount S q n ≤ (n+1)^(Fintype.card ι)*(q*(Fintype.card ι*n+1)) := by
  classical
  let K := Fintype.card ι
  let Codes := (ι → Fin (n+1)) × Fin q × Fin (K*n+1)
  have hqi : (0:ℤ)<q := by exact_mod_cast hq
  let counts (w : Word ι n) (i : ι) : Fin (n+1) := ⟨(kind w).count i,Nat.lt_succ_of_le
    (by simpa [kind] using Multiset.count_le_card i (kind w))⟩
  let res (w : Word ι n) : Fin q := ⟨(Signed.cell S w % (q:ℤ)).toNat,(Int.toNat_lt' hq).mpr (Int.emod_lt_of_pos _ hqi)⟩
  let bucket (w : Word ι n) : Fin (K*n+1) := ⟨(cellWords S w).card.log2,Nat.lt_succ_of_le (bucket_le S n w)⟩
  let code (w : Word ι n) : Codes := (counts w,res w,bucket w)
  have determines (u v : Word ι n) (h : code u=code v) : key S q u=key S q v := by
    have hk : kind u=kind v := Multiset.ext.mpr (fun i => congrArg (fun z : Codes => (z.1 i).val) h)
    have hr := congrArg (fun z : Codes => (z.2.1.val:ℤ)) h
    change (((Signed.cell S u % (q:ℤ)).toNat):ℤ) = (((Signed.cell S v % (q:ℤ)).toNat):ℤ) at hr
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hqi.ne'),Int.toNat_of_nonneg (Int.emod_nonneg _ hqi.ne')] at hr
    have hb := congrArg (fun z : Codes => z.2.2.val) h
    change (cellWords S u).card.log2 = (cellWords S v).card.log2 at hb
    simp only [key,hk,hr,hb]
  let G := univ.image (key S q (n := n))
  let word (x : G) : Word ι n := Classical.choose (mem_image.mp x.property)
  have repr (x : G) : key S q (word x)=x.val := (Classical.choose_spec (mem_image.mp x.property)).2
  have inject : Function.Injective (fun x : G => code (word x)) := by
    intro x y h
    exact Subtype.ext ((repr x).symm.trans ((determines (word x) (word y) h).trans (repr y)))
  have card := Fintype.card_le_of_injective (fun x : G => code (word x)) inject
  simpa only [Fintype.card_coe,Codes,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,G,keyCount,K] using card

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.bucket_le
#print axioms BanajiYu.Signed.Threshold.key_count_le
