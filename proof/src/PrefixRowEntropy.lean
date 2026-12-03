import CoarseMixture

/-! A fine-scale prefix entropy surplus forces positive total mass of coarse
prefix cells whose normalized input has positive entropy in tail coordinates. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory
noncomputable section

lemma sum_real_weights {I : Type*} [Fintype I] (w : PMF I) : (∑ i, (w i).toReal) = 1 := by
  have total : (∑ i, w i) = 1 := by simpa only [tsum_fintype] using w.tsum_coe
  rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _),total,ENNReal.toReal_one]

theorem prefix_row_entropy (π : Measure ℝ) [IsProbabilityMeasure π] (R : ℝ)
    (hπ : ∀ᵐ x ∂π, |x| ≤ R) (j m : ℕ) :
    (dyadicBits π (j+m)-dyadicBits π j)*Real.log 2 =
      ∑ i : cells R j, (coarseWeights π R hπ j i).toReal *
        (dyadicBits (cellProbability π j i.val) (j+m)*Real.log 2) := by
  let I := cells R j
  let P := table π (mesh j) (mesh (j+m)) I (cells R (j+m))
  have rowE (i : I) : row P i = (coarseWeights π R hπ j i).toReal := row_mass π R hπ j m i
  have rowQ (i : I) : row P i * entropy P i = (coarseWeights π R hπ j i).toReal *
      (dyadicBits (cellProbability π j i.val) (j+m)*Real.log 2) := by
    rw [rowE]
    by_cases hz : π (cellSet j i.val) = 0
    · change (π (cellSet j i.val)).toReal * _ = (π (cellSet j i.val)).toReal * _
      rw [hz,ENNReal.toReal_zero,zero_mul,zero_mul]
    · rw [cellProbability_pos π j _ hz,conditional_entropy π R hπ]
  rw [sub_mul,← meshH_in_bits π R hπ,← meshH_in_bits π R hπ,← mesh_chain π R hπ]
  exact sum_congr rfl fun i _ => rowQ i

theorem restore_row (π : Measure ℝ) [IsFiniteMeasure π] {s : ℝ} (hs : s ≠ 0) (j : ℕ) (k : ℤ) :
    toPhysical (rowInput π s j k) s (k*mesh j) = (cellProbability π j k : Measure ℝ) := by
  let c := (k:ℝ)*mesh j
  let f := fun x : ℝ => (x-c)/s
  let g := fun x : ℝ => c+s*x
  have mf : Measurable f := (measurable_id.sub measurable_const).div_const _
  have mg : Measurable g := measurable_const.add (measurable_const.mul measurable_id)
  change (((cellProbability π j k : Measure ℝ).map f).map g) = _
  rw [Measure.map_map mg mf,show g ∘ f = id from by
    funext x
    change c+s*((x-c)/s)=x
    field_simp; ring,Measure.map_id]

lemma row_input_abs (π : Measure ℝ) [IsFiniteMeasure π] {s A : ℝ} (hs : 0 < s)
    (j : ℕ) (k : ℤ) (hA : mesh j ≤ A*s) : ∀ᵐ x ∂(rowInput π s j k), |x| ≤ A :=
  (row_input_support π hs j k hA).mono fun _ hx => by simpa only [abs_of_nonneg hx.1] using hx.2

lemma mul_mesh (j m : ℕ) : mesh (j+m) = mesh j * mesh m := by simp [mesh,pow_add,mul_comm]

theorem row_input_fine (π : Measure ℝ) [IsFiniteMeasure π] {s A : ℝ} (hs : 0 < s)
    (j m : ℕ) (k : ℤ) (hstop : s ≤ mesh j) (hA : mesh j ≤ A*s) :
    dyadicBits (cellProbability π j k) (j+m)*Real.log 2 ≤
      dyadicBits (rowInput π s j k) m*Real.log 2 + 3 := by
  let inst := row_input_prob π s j k
  have test : |s| * mesh m ≤ (1:ℕ)*mesh (j+m) := by
    rw [abs_of_pos hs,mul_mesh,Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right hstop (by unfold mesh; positivity)
  have h := affine_mesh_upper (rowInput π s j k) (row_input_abs π hs j k hA) s (k*mesh j) m (j+m) 1 test
  change dyadicBits (toPhysical (rowInput π s j k) s (k*mesh j)) (j+m)*Real.log 2 ≤ _ at h
  rw [restore_row π hs.ne' j k] at h
  norm_num at h ⊢
  exact h

def highInputMass (π : Measure ℝ) [IsProbabilityMeasure π] (s R : ℝ) (hπ : ∀ᵐ x ∂π, |x| ≤ R)
    (j m : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact ∑ i : cells R j, if ε < dyadicBits (rowInput π s j i.val) m / m then
    (coarseWeights π R hπ j i).toReal else 0

/-- An upper bound for prefix entropy surplus in terms of the true input
rows that pass the same strict positive-entropy test as the inverse theorem. -/
theorem prefix_input_mass (π : Measure ℝ) [IsProbabilityMeasure π] {s R A ε : ℝ}
    (hπ : ∀ᵐ x ∂π, |x| ≤ R) (hs : 0 < s) (j m : ℕ) (hm : 0 < m)
    (hstop : s ≤ mesh j) (hA : mesh j ≤ A*s) (he : 0 ≤ ε) :
    (dyadicBits π (j+m)-dyadicBits π j)*Real.log 2 ≤ ε*m*Real.log 2+3+
      highInputMass π s R hπ j m ε*(m*Real.log 2+Real.log (2*(⌈A⌉₊:ℝ)+1)+1) := by
  classical
  let I := cells R j
  let w := coarseWeights π R hπ j
  let h := fun i : I => dyadicBits (rowInput π s j i.val) m
  let cap := m*Real.log 2+Real.log (2*(⌈A⌉₊:ℝ)+1)+1
  let t := ε*m*Real.log 2+3
  let part := fun i : I => if ε < h i/m then (w i).toReal else 0
  have mr : 0 < (m:ℝ) := by exact_mod_cast hm
  have logp := (Real.log_pos one_lt_two).le
  have test (i : I) : (w i).toReal*(dyadicBits (cellProbability π j i.val) (j+m)*Real.log 2) ≤
      (w i).toReal*t + part i*cap := by
    have fine := row_input_fine π hs j m i.val hstop hA
    have hn : 0 ≤ (w i).toReal := ENNReal.toReal_nonneg
    by_cases hpass : ε < h i/m
    · have inst := row_input_prob π s j i.val
      have env := (mesh_envelope (rowInput π s j i.val) A m).2
      rw [meshH_in_bits _ _ (row_input_abs π hs j i.val hA)] at env
      have upper : dyadicBits (cellProbability π j i.val) (j+m)*Real.log 2 ≤ t+cap := by
        dsimp [t,cap]; linarith [mul_nonneg (mul_nonneg he mr.le) logp]
      simpa only [part,ite_eq_left hpass,mul_add] using mul_le_mul_of_nonneg_left upper hn
    · have lowu := mul_le_mul_of_nonneg_right ((div_le_iff₀ mr).mp (le_of_not_gt hpass)) logp
      have upper : dyadicBits (cellProbability π j i.val) (j+m)*Real.log 2 ≤ t := by
        change dyadicBits (rowInput π s j i.val) m*Real.log 2 ≤ ε*m*Real.log 2 at lowu
        dsimp [t]; linarith
      simpa only [part,ite_eq_right hpass,zero_mul,add_zero] using mul_le_mul_of_nonneg_left upper hn
  rw [prefix_row_entropy π R hπ j m]
  apply (sum_le_sum (fun i _ => test i)).trans_eq
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_real_weights w,one_mul]
  rfl

end
end BanajiYu.Components

#print axioms BanajiYu.Components.prefix_row_entropy
#print axioms BanajiYu.Components.restore_row
#print axioms BanajiYu.Components.row_input_fine
#print axioms BanajiYu.Components.prefix_input_mass
