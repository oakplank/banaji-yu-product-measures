import RealReindex

/-! Distinct words of the sampled real-time map separate in an actual coordinate,
at the precise physical scale. This statement holds for every original rule path. -/
namespace BanajiYu.Signed.RealClock
open Finset MeasureTheory ProbabilityTheory Prefix Stationary
open scoped BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0≤τ) (P : Paths C)

abbrev SampleWord (m : ℕ) := physicalWord (A := Picks C τ) (step C τ hτ) (shape C τ) P m
def originalTuples {m : ℕ} (u : SampleWord C τ hτ P m) : Prefixes C P τ m := fun j => unpack C τ hτ P j (u j)

theorem originalTuples_injective (m : ℕ) : Function.Injective (originalTuples C τ hτ P (m := m)) := by
  intro u v h
  funext j
  exact unpack_injective C τ hτ P j (congrFun h j)

theorem coordinate_value {m : ℕ} (u : SampleWord C τ hτ P m) (v : Histories C P)
    (hv : realizes C P τ (originalTuples C τ hτ P u) v) (i : Fin (k+1)) :
    coordinatePrefix (step C τ hτ) (shape C τ) (vectorDigit C τ) (Real.exp (-τ)) P m u i =
      oneSum C P τ v m i := by
  let c := cuts C P τ i
  let F := fun r => weight (P i) r*thickOffset (S := (C i).sys) ((P i).rule r) (v i r).val
  unfold coordinatePrefix
  calc
    _ = ∑ j : Fin m,(sign (P i)*Real.exp (P i).age)*∑ a : Fin (c (j+1)-c j),F (c j+a) := by
      apply sum_congr rfl
      intro j _
      rw [step_coordinate C τ hτ P j (u j) i]
      apply congrArg ((sign (P i)*Real.exp (P i).age)* ·)
      apply sum_congr rfl
      intro a _
      have eqn := congrArg Subtype.val (hv j i a)
      change (v i (c j+a)).val = (unpack C τ hτ P j (u j) i a).val at eqn
      change _ = weight (P i) (c j+a) * thickOffset (S := (C i).sys) ((P i).rule (c j+a)) (v i (c j+a)).val
      rw [eqn]
    _ = _ := by rw [← mul_sum,Signed.sum_chunks c (cuts_zero C P τ i) (cuts_mono C P τ hτ i)]; rfl

theorem sum_difference (u v : Histories C P) (m : ℕ) (i : Fin (k+1)) :
    oneSum C P τ u m i-oneSum C P τ v m i = displacement C P τ u v m i := by
  have h := difference_sum (P i) (u i) (v i) 0 (cuts C P τ i m) (C i).sys.lo
  have atZero (f : History (q := (C i).q) (P i)) (t : ℕ) :
      (f (0+t)).val = (f t).val := congrArg (fun j => (f j).val) (Nat.zero_add t)
  simp only [weight_zero,atZero,Nat.zero_add,one_mul,mul_sub,sum_sub_distrib] at h
  simp only [displacement,h,oneSum]
  ring

theorem original_real_vector_gap {m : ℕ} (u v : SampleWord C τ hτ P m) (different : u ≠ v) :
    ∃ i,Real.exp (-τ*m) ≤ |coordinatePrefix (step C τ hτ) (shape C τ) (vectorDigit C τ)
      (Real.exp (-τ)) P m u i-coordinatePrefix (step C τ hτ) (shape C τ) (vectorDigit C τ) (Real.exp (-τ)) P m v i| := by
  obtain ⟨a,ha⟩ := exists_realization C P τ hτ (originalTuples C τ hτ P u)
  obtain ⟨b,hb⟩ := exists_realization C P τ hτ (originalTuples C τ hτ P v)
  have ne := (originalTuples_injective C τ hτ P m).ne different
  obtain ⟨i,hi⟩ := coordinate_gap C P τ hτ ne a b ha hb
  refine ⟨i,?_⟩
  rw [coordinate_value C τ hτ P u a ha i,coordinate_value C τ hτ P v b hb i,sum_difference]
  exact hi

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.coordinate_value
#print axioms BanajiYu.Signed.RealClock.original_real_vector_gap
