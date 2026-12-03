import NaturalEntropy
import BranchThreshold

/-! Count inverse multiplicity inside each disclosed rank. A whole rank
fiber contributes at most the inverse of its lower cell population. -/
namespace BanajiYu.Signed.Threshold
open Finset
open scoped BigOperators
noncomputable section

theorem group_cost {W : Type*} (s : Finset W) (rank m A : W → ℕ) (M : ℕ) (hM : 0<M)
    (lo : ∀ w ∈ s,M ≤ m w) (hi : ∀ w ∈ s,rank w < 2*M)
    (fiber : ∀ w ∈ s,A w = (s.filter (fun z => rank z = rank w)).card) :
    (∑ w ∈ s,(1:ℝ)/((m w:ℝ)*A w)) ≤ 2 := by
  classical
  have into : (s : Set W).MapsTo rank (range (2*M)) := fun w hw => mem_range.mpr (hi w hw)
  rw [← sum_fiberwise_of_maps_to into]
  have pos : 0<(M:ℝ) := by exact_mod_cast hM
  calc
    _ ≤ ∑ _j ∈ range (2*M),(M:ℝ)⁻¹ := by
      apply sum_le_sum
      intro j _
      let L := s.filter (fun w => rank w=j)
      change (∑ w ∈ L,(1:ℝ)/((m w:ℝ)*A w)) ≤ _
      rcases L.eq_empty_or_nonempty with empty|hne
      · simp [empty,pos.le]
      have hp : (L.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr hne).ne'
      calc
        _ ≤ ∑ _w ∈ L,(M:ℝ)⁻¹*(L.card:ℝ)⁻¹ := by
          apply sum_le_sum
          intro w hw
          obtain ⟨hs,eqn⟩ := mem_filter.mp hw
          have count : A w=L.card := by rw [fiber w hs,eqn]
          rw [count,one_div,mul_inv]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact inv_anti₀ pos (by exact_mod_cast lo w hs)
        _ = _ := by simp only [sum_const,nsmul_eq_mul]; field_simp
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]; field_simp

theorem rank_cost {W G : Type*} [Fintype W] [DecidableEq G] (key : W → G) (rank m : W → ℕ)
    (M : G → ℕ) (pos : ∀ w,0<M (key w)) (lo : ∀ w,M (key w) ≤ m w) (hi : ∀ w,rank w < 2*M (key w)) :
    (∑ w,(1:ℝ)/((m w:ℝ)*multiplicity (fun z => (key z,rank z)) (key w,rank w))) ≤
      2*((univ.image key).card:ℝ) := by
  classical
  let A := fun w => multiplicity (fun z => (key z,rank z)) (key w,rank w)
  let Gs := univ.image key
  have into : ((univ : Finset W) : Set W).MapsTo key Gs := fun w _ => mem_image_of_mem key (mem_univ w)
  change (∑ w,(1:ℝ)/((m w:ℝ)*A w)) ≤ _
  rw [← sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ _g ∈ Gs,(2:ℝ) := by
      apply sum_le_sum
      intro g hg
      obtain ⟨z,_,rfl⟩ := mem_image.mp hg
      let s := univ.filter (fun w => key w=key z)
      apply group_cost s rank m A (M (key z)) (pos z)
      · intro w hw
        rw [← (mem_filter.mp hw).2]
        exact lo w
      · intro w hw
        rw [← (mem_filter.mp hw).2]
        exact hi w
      · intro w hw
        have eqn := (mem_filter.mp hw).2
        unfold A multiplicity
        congr 1
        ext x
        simp only [s,mem_filter,mem_univ,true_and,Prod.mk.injEq,eqn]
    _ = _ := by simp [Gs,mul_comm]

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.group_cost
#print axioms BanajiYu.Signed.Threshold.rank_cost
