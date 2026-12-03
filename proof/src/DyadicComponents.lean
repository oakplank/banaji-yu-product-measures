import HighComponents

/-! Identify the finite joint tables with entropy of the normalized
restriction of the Borel measure to the sampled dyadic cell. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators Topology
noncomputable section

def cellSet (j : ℕ) (k : ℤ) : Set ℝ := {x | bin (mesh j) x = k}
def conditional (ν : Measure ℝ) (j : ℕ) (k : ℤ) : Measure ℝ :=
  (ν (cellSet j k))⁻¹ • ν.restrict (cellSet j k)

lemma cell_meas (j : ℕ) (k : ℤ) : MeasurableSet (cellSet j k) :=
  measurableSet_eq_fun ((measurable_id.div_const _).floor) measurable_const

/-- The bin indexed by floor is the usual left-closed, right-open dyadic cell. -/
theorem cell_interval (j : ℕ) (k : ℤ) : cellSet j k = Set.Ico ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) := by
  ext x
  change ⌊x/mesh j⌋ = k ↔ _ ∧ _
  rw [Int.floor_eq_iff]
  have pos : 0 < (2:ℝ)^j := by positivity
  rw [div_le_iff₀ pos,lt_div_iff₀ pos]
  simp only [mesh,div_inv_eq_mul]

private lemma cell_disjoint (j : ℕ) {k l : ℤ} (hne : k ≠ l) :
    Disjoint (cellSet j k) (cellSet j l) := by
  apply Set.disjoint_left.mpr
  intro _ hx hy
  exact hne (hx.symm.trans hy)

lemma row_mass (ν : Measure ℝ) [IsFiniteMeasure ν] (rad : ℝ) (hs : ∀ᵐ x ∂ν, |x| ≤ rad)
    (j m : ℕ) (i : cells rad j) :
    row (table ν (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))) i = ν.real (cellSet j i.val) := by
  let J := cells rad (j+m)
  let F := fun v : J => cellSet j i.val ∩ cellSet (j+m) v.val
  have dis : Set.PairwiseDisjoint (univ : Finset J) F := by
    intro v _ w _ hvw
    exact (cell_disjoint (j+m) (fun he => hvw (Subtype.ext he))).mono Set.inter_subset_right Set.inter_subset_right
  change (∑ v : J, ν.real (F v)) = _
  rw [← measureReal_biUnion_finset dis (fun v _ => (cell_meas ..).inter (cell_meas ..))]
  apply measureReal_congr
  filter_upwards [hs] with x hx
  apply propext
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,hv⟩ := Set.mem_iUnion.mp hv
    exact hv.1
  · intro h
    let v : J := ⟨_,in_cells rad (j+m) hx⟩
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨mem_univ _,h,rfl⟩⟩

/-- Finite cell sum in nats for any measure carried by the stated interval.
This includes the zero conditional measure of a zero-mass cell. -/
private lemma bits_for_cells (ν : Measure ℝ) (rad : ℝ) (hs : ∀ᵐ x ∂ν, |x| ≤ rad) (j : ℕ) :
    dyadicBits ν j * Real.log 2 = meshH ν rad j := by
  have m : Measurable (cell j) := by unfold cell; fun_prop
  have ev (v : ℤ) : (cell j) ⁻¹' {v} = cellSet j v := by
    ext x
    change cell j x = v ↔ bin (mesh j) x = v
    rw [mbin]
  have term (v : ℤ) : summand ((ν.map (cell j)) {v}) = Real.negMulLog (ν.real (cellSet j v)) := by
    rw [Measure.map_apply m (measurableSet_singleton _),ev]
    simp [summand,Real.negMulLog,Measure.real]
  have off (v : ℤ) (hv : v ∉ cells rad j) : Real.negMulLog (ν.real (cellSet j v)) = 0 := by
    have zero : ν.real (cellSet j v) = ν.real ∅ := by
      apply measureReal_congr
      filter_upwards [hs] with x hx
      apply propext
      change bin (mesh j) x = v ↔ False
      exact iff_false_intro (fun he => hv (he ▸ in_cells rad j hx))
    simp [zero]
  unfold dyadicBits
  rw [div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  simp_rw [term]
  rw [tsum_eq_sum off]
  exact ((cells rad j).sum_coe_sort (fun v => Real.negMulLog (ν.real (cellSet j v)))).symm

/-- The entropy of every table row equals the Shannon entropy of the actual
conditional law on that row, including the zero-mass convention. -/
theorem conditional_entropy (ν : Measure ℝ) [IsFiniteMeasure ν] (rad : ℝ) (hs : ∀ᵐ x ∂ν, |x| ≤ rad)
    (j m : ℕ) (i : cells rad j) :
    dyadicBits (conditional ν j i.val) (j+m) * Real.log 2 =
      entropy (table ν (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))) i := by
  have ac : conditional ν j i.val ≪ ν := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  rw [bits_for_cells _ rad (ac.ae_le hs)]
  unfold meshH entropy
  apply sum_congr rfl
  intro v _
  apply congrArg Real.negMulLog
  change (conditional ν j i.val).real (cellSet (j+m) v.val) = _
  rw [row_mass ν rad hs,conditional,measureReal_ennreal_smul_apply,measureReal_restrict_apply (cell_meas (j+m) v.val),
    ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv,Set.inter_comm]
  rfl

/-- The mass in the finite upper bound is exactly the probability of high
entropy for the sampled normalized Borel restriction. -/
theorem upper_eq_conditional (ν : Measure ℝ) [IsFiniteMeasure ν] (rad U : ℝ)
    (hs : ∀ᵐ x ∂ν, |x| ≤ rad) (j m : ℕ) :
    upperMass ν rad U j m =
      ν.real {x | U ≤ dyadicBits (conditional ν j (bin (mesh j) x)) (j+m) * Real.log 2} := by
  classical
  let I := cells rad j
  let P := table ν (mesh j) (mesh (j+m)) I (cells rad (j+m))
  let S := univ.filter (fun i : I => U ≤ entropy P i)
  change (∑ i : I, if U ≤ entropy P i then row P i else 0) = _
  rw [← sum_filter]
  change (∑ i ∈ S, row P i) = _
  have dis : Set.PairwiseDisjoint S (fun i : I => cellSet j i.val) :=
    fun _ _ _ _ he => cell_disjoint j (fun h => he (Subtype.ext h))
  simp_rw [show ∀ i : I, row P i = ν.real (cellSet j i.val) from row_mass ν rad hs j m]
  rw [← measureReal_biUnion_finset dis (fun i _ => cell_meas ..)]
  apply measureReal_congr
  filter_upwards [hs] with x hx
  apply propext
  change (x ∈ ⋃ i ∈ S, cellSet j i.val) ↔ _
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨hin,he⟩ := Set.mem_iUnion.mp hi
    change bin (mesh j) x = i.val at he
    exact (show U ≤ dyadicBits (conditional ν j (bin (mesh j) x)) (j+m) * Real.log 2 from by
      rw [he,conditional_entropy ν rad hs]
      exact (mem_filter.mp hin).2)
  · intro h
    let i : I := ⟨_,in_cells rad j hx⟩
    have hi : U ≤ dyadicBits (conditional ν j i.val) (j+m)*Real.log 2 := h
    rw [conditional_entropy ν rad hs] at hi
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩

end
end BanajiYu.Components

#print axioms BanajiYu.Components.cell_interval
#print axioms BanajiYu.Components.conditional_entropy
#print axioms BanajiYu.Components.upper_eq_conditional
