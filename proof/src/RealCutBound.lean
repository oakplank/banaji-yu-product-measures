import RealRoofs

/-! Finite original rule sets bound the number of retired words in any one
fixed physical step, uniformly in the full path and its residual initial age. -/
namespace BanajiYu.Signed.RealClock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) (n : ℕ)

def maxRoof := ∑ R : Rule ι n,roof S R

theorem roof_le_max (R : Rule ι n) : roof S R ≤ maxRoof S n :=
  single_le_sum (fun R _ => (roof_pos S R).le) (mem_univ R)

theorem uniform_cuts (t : ℝ) : ∃ B : ℕ,∀ P : State S n,cut P t ≤ B := by
  classical
  let values := insert (1:ℝ) (univ.image (fun R : Rule ι n => roof S R))
  have hne : values.Nonempty := ⟨1,mem_insert_self ..⟩
  let c := values.min' hne
  have hc : 0<c := by
    have hm := values.min'_mem hne
    change c ∈ insert (1:ℝ) (univ.image (fun R : Rule ι n => roof S R)) at hm
    rcases mem_insert.mp hm with h|h
    · rw [h]
      norm_num
    · obtain ⟨R,_,eqn⟩ := mem_image.mp h
      exact eqn ▸ roof_pos S R
  have low (R : Rule ι n) : c ≤ roof S R :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ R)))
  obtain ⟨B,hB⟩ := exists_nat_gt ((maxRoof S n+t)/c)
  refine ⟨B,?_⟩
  intro P
  apply Nat.find_min'
  have lower : (B:ℝ)*c ≤ elapsed P B := by
    calc
      _ = ∑ _i ∈ range B,c := by simp
      _ ≤ _ := sum_le_sum fun i _ => low (P.rule i)
  have age := P.inside.le.trans (roof_le_max S n (P.rule 0))
  have upper := (div_lt_iff₀ hc).mp hB
  linarith [(elapsed_mono P) (Nat.lt_succ_self B)]

def capacity (t : ℝ) := Classical.choose (uniform_cuts S n t)

theorem cut_le_capacity (t : ℝ) (P : State S n) : cut P t ≤ capacity S n t :=
  Classical.choose_spec (uniform_cuts S n t) P

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.cut_le_capacity
