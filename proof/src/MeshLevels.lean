import ScalarComponents

/-! Average component entropy on the actual dyadic mesh. Entropy in this module
is measured in nats, unless a theorem explicitly refers to dyadicBits. -/
namespace BanajiYu.Components
open Finset MeasureTheory BanajiYu.Prefix BanajiYu.TailMass
open scoped ENNReal BigOperators
noncomputable section

theorem entropy_chain {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    (∑ i, row p i * entropy p i) = (∑ i, ∑ j, Real.negMulLog (p i j)) -
      ∑ i, Real.negMulLog (row p i) := by
  have per (i : I) : ∑ j, Real.negMulLog (p i j) =
      row p i * entropy p i + Real.negMulLog (row p i) := by
    let s := row p i
    by_cases hs : s = 0
    · have hz (j) : p i j = 0 := le_antisymm ((single_le_sum (fun k _ => hp i k) (mem_univ j)).trans hs.le) (hp ..)
      simp [show row p i = 0 from hs,hz]
    · have eq (j : J) : Real.negMulLog (p i j) =
          s*Real.negMulLog (p i j/s) + (p i j/s)*Real.negMulLog s := by
        rw [← Real.negMulLog_mul,div_mul_cancel₀ _ hs]
      have mass : ∑ j, p i j / s = 1 := by rw [← sum_div]; exact div_self hs
      simp_rw [eq]
      rw [sum_add_distrib,← mul_sum,← sum_mul,mass,one_mul]
      rfl
  simp_rw [per,sum_add_distrib,add_sub_cancel_right]

def mesh (n : ℕ) := ((2:ℝ)^n)⁻¹
def cells (R : ℝ) (n : ℕ) := Icc (bin (mesh n) (-R)) (bin (mesh n) R)

lemma mbin (n : ℕ) (x : ℝ) : bin (mesh n) x = cell n x := by
  simp [bin,mesh,cell,div_eq_mul_inv,mul_comm]

private lemma nested (j m : ℕ) (x : ℝ) : cell (j+m) x / (2:ℤ)^m = cell j x := by
  unfold cell
  have h := Int.floor_div_natCast ((2:ℝ)^(j+m)*x) (2^m)
  push_cast at h
  rw [← h,pow_add]
  congr 1
  field_simp

lemma in_cells (R : ℝ) (j : ℕ) {x : ℝ} (hx : |x| ≤ R) : bin (mesh j) x ∈ cells R j := by
  have hnon : 0 ≤ mesh j := by unfold mesh; positivity
  exact mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hx).1 hnon),
    Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hx).2 hnon)⟩

def meshH (ν : Measure ℝ) (R : ℝ) (n : ℕ) :=
  ∑ i : cells R n, Real.negMulLog (ν.real {x | bin (mesh n) x = i.val})

theorem meshH_in_bits (ν : Measure ℝ) [IsProbabilityMeasure ν] (R : ℝ)
    (hν : ∀ᵐ x ∂ν, |x| ≤ R) (n : ℕ) : meshH ν R n = dyadicBits ν n * Real.log 2 := by
  have hp := dyadicBits_of_sample ν measurable_id hν n
  rw [Measure.map_id] at hp
  rw [hp,div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  exact (cells R n).sum_coe_sort (fun z : ℤ => Real.negMulLog (ν.real {x | bin (mesh n) x = z}))

/-- Ordinary coarse components form an exact nested partition. The sum of their
entropies weighted by their original probabilities is a difference of mesh entropies. -/
theorem mesh_chain (ν : Measure ℝ) [IsProbabilityMeasure ν] (R : ℝ)
    (hν : ∀ᵐ x ∂ν, |x| ≤ R) (j m : ℕ) :
    let P := table ν (mesh j) (mesh (j+m)) (cells R j) (cells R (j+m))
    (∑ i, row P i * entropy P i) = meshH ν R (j+m) - meshH ν R j := by
  classical
  let I := cells R j
  let J := cells R (j+m)
  let P := table ν (mesh j) (mesh (j+m)) I J
  let A (i : I) := {x | bin (mesh j) x = i.val}
  let B (v : J) := {x | bin (mesh (j+m)) x = v.val}
  have mB (v : J) : MeasurableSet (B v) :=
    measurableSet_eq_fun ((measurable_id.div_const _).floor) measurable_const
  have rowE (i : I) : row P i = ν.real (A i) := by
    let U := fun v : J => A i ∩ B v
    have dis : Set.PairwiseDisjoint (univ : Finset J) U := by
      intro v _ l _ h
      apply Set.disjoint_left.mpr
      intro x xv xl
      exact h (Subtype.ext (xv.2.symm.trans xl.2))
    have hA : MeasurableSet (A i) := measurableSet_eq_fun ((measurable_id.div_const _).floor) measurable_const
    change (∑ v, ν.real (U v)) = _
    rw [← measureReal_biUnion_finset dis (fun v _ => hA.inter (mB v))]
    apply measureReal_congr
    filter_upwards [hν] with x hx
    apply propext
    change (x ∈ ⋃ v ∈ (univ : Finset J), U v) ↔ x ∈ A i
    constructor
    · intro hx'
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx'
      obtain ⟨_,hmem⟩ := Set.mem_iUnion.mp hv
      exact hmem.1
    · intro ha
      let v : J := ⟨_,in_cells R _ hx⟩
      exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨mem_univ _,ha,rfl⟩⟩
  let parent := fun v : J => v.val/(2:ℤ)^m
  have par (v : J) : parent v ∈ I := by
    have hv := mem_Icc.mp v.property
    apply mem_Icc.mpr
    have lo := Int.ediv_le_ediv (show 0 < (2:ℤ)^m by positivity) hv.1
    have hi := Int.ediv_le_ediv (show 0 < (2:ℤ)^m by positivity) hv.2
    simpa only [I,J,cells,mbin,nested,parent] using And.intro lo hi
  have joint (i : I) (v : J) : P i v = if parent v = i.val then ν.real (B v) else 0 := by
    have key {x} (hx : x ∈ B v) : bin (mesh j) x = parent v := by
      change bin (mesh (j+m)) x = v.val at hx
      simp only [parent,← hx,mbin,nested]
    by_cases he : parent v = i.val
    · rw [ite_eq_left he]
      exact congrArg ν.real (Set.inter_eq_right.mpr (fun x hx => (key hx).trans he) : A i ∩ B v = B v)
    · rw [ite_eq_right he]
      change ν.real (A i ∩ B v) = 0
      rw [Set.disjoint_iff_inter_eq_empty.mp (by
        apply Set.disjoint_left.mpr
        intro x ha hb
        exact he ((key hb).symm.trans ha)),measureReal_empty]
  have col (v : J) : ∑ i : I, Real.negMulLog (P i v) = Real.negMulLog (ν.real (B v)) := by
    let q : I := ⟨_,par v⟩
    rw [sum_eq_single q]
    · rw [joint,ite_eq_left (rfl : parent v = q.val)]
    · intro i _ hi
      have he : parent v ≠ i.val := fun h => hi (Subtype.ext h.symm)
      simp [joint,he]
    · simp
  change (∑ i, row P i * entropy P i) = _
  rw [entropy_chain P (fun _ _ => measureReal_nonneg), sum_comm]
  simp_rw [col,rowE]
  rfl

/-- Telescoping over consecutive starting levels leaves exactly two blocks
of boundary terms. This is an identity for a single actual measure. -/
theorem level_sum (a : ℕ → ℝ) (n m : ℕ) :
    (∑ j ∈ range n, (a (j+m)-a j)) = ∑ j ∈ range m, (a (n+j)-a j) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have h := sum_range_add a m n
  have h' := sum_range_add a n m
  rw [Nat.add_comm m n] at h
  have heq : ∑ x ∈ range n, a (x+m) = ∑ x ∈ range n, a (m+x) := sum_congr rfl (fun _ _ => by rw [Nat.add_comm])
  linarith

/-- Total coarse mass when the two recorded ranges cover the law. -/
theorem rows_total (ν : Measure ℝ) [IsProbabilityMeasure ν] (R : ℝ)
    (hν : ∀ᵐ x ∂ν, |x| ≤ R) (j m : ℕ) :
    let P := table ν (mesh j) (mesh (j+m)) (cells R j) (cells R (j+m))
    ∑ i, row P i = 1 := by
  let I := cells R j
  let J := cells R (j+m)
  let E := fun q : I × J => {x | bin (mesh j) x = q.1.val ∧ bin (mesh (j+m)) x = q.2.val}
  have hd : Set.PairwiseDisjoint (univ : Finset (I × J)) E := by
    intro q _ v _ he
    apply Set.disjoint_left.mpr
    intro x hq hv
    exact he (Prod.ext (Subtype.ext (hq.1.symm.trans hv.1)) (Subtype.ext (hq.2.symm.trans hv.2)))
  change (∑ i : I, ∑ v : J, ν.real (E (i,v))) = 1
  rw [← Fintype.sum_prod_type (fun q : I × J => ν.real (E q)),
    ← measureReal_biUnion_finset hd (fun q _ => event_meas' _ _ _ _)]
  rw [← probReal_univ (μ := ν)]
  apply measureReal_congr
  filter_upwards [hν] with x hx
  apply propext
  change (x ∈ ⋃ q ∈ (univ : Finset (I × J)), E q) ↔ _
  refine ⟨fun _ => True.intro, fun _ => ?_⟩
  let q : I × J := (⟨_,in_cells R _ hx⟩,⟨_,in_cells R _ hx⟩)
  exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_univ _,rfl,rfl⟩⟩
where
  event_meas' (H h : ℝ) (i v : ℤ) : MeasurableSet {x | bin H x = i ∧ bin h x = v} :=
    (measurableSet_eq_fun ((measurable_id.div_const H).floor) measurable_const).inter
    (measurableSet_eq_fun ((measurable_id.div_const h).floor) measurable_const)

/-- Mass of components of entropy at least U over all n starting levels.
The two boundary sums are entropies of the actual scalar law. -/
theorem high_component_mass (ν : Measure ℝ) [IsProbabilityMeasure ν] (R : ℝ)
    (hν : ∀ᵐ x ∂ν, |x| ≤ R) (n m : ℕ) {L U : ℝ} (hU : L < U) :
    let P := fun j => table ν (mesh j) (mesh (j+m)) (cells R j) (cells R (j+m))
    (∑ j ∈ range n, ∑ i ∈ univ.filter (fun i => U ≤ entropy (P j) i), row (P j) i) * (U-L) ≤
      (∑ v ∈ range m, (meshH ν R (n+v)-meshH ν R v)) - n*L +
      (∑ j ∈ range n, ∑ i, row (P j) i * max 0 (L-entropy (P j) i)) := by
  classical
  let P := fun j => table ν (mesh j) (mesh (j+m)) (cells R j) (cells R (j+m))
  let top := fun j => ∑ i ∈ univ.filter (fun i => U ≤ entropy (P j) i), row (P j) i
  let loss := fun j => ∑ i, row (P j) i * max 0 (L-entropy (P j) i)
  have per (j) : top j*(U-L) ≤ (meshH ν R (j+m)-meshH ν R j)-L + loss j := by
    have hr (i) : 0 ≤ row (P j) i := sum_nonneg (fun _ _ => measureReal_nonneg)
    exact (le_div_iff₀ (sub_pos.mpr hU)).mp (upper_exception (row (P j)) (entropy (P j)) hr
      (rows_total ν R hν j m) hU (a := (meshH ν R (j+m)-meshH ν R j)-L)
      (by linarith [mesh_chain ν R hν j m]) le_rfl)
  have all := sum_le_sum (s := range n) (fun j _ => per j)
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,level_sum] at all
  simpa only [sum_const,card_range,nsmul_eq_mul] using all

end
end BanajiYu.Components

#print axioms BanajiYu.Components.meshH_in_bits
#print axioms BanajiYu.Components.mesh_chain
#print axioms BanajiYu.Components.level_sum
#print axioms BanajiYu.Components.rows_total
#print axioms BanajiYu.Components.high_component_mass
