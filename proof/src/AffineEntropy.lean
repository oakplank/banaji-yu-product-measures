import ExactTail

/-! Global dyadic entropy is stable up to a constant when comparable cell
widths are related by an affine change of coordinates. The constant is
independent of the translation, support radius and observed probability law. -/
namespace BanajiYu.Components
open Finset MeasureTheory Prefix TailMass Filter
open scoped ENNReal BigOperators
noncomputable section

private lemma joint_cost {I J : Type*} [Fintype I] [Fintype J] (P : I → J → ℝ)
    (hn : ∀ i v, 0 ≤ P i v) (sumP : ∑ i, row P i ≤ 1) (K : ℕ)
    (sup : ∀ i, ∃ S : Finset J, S.card ≤ K ∧ ∀ v ∉ S, P i v = 0) :
    (∑ v, Real.negMulLog (∑ i, P i v)) ≤ (∑ i, Real.negMulLog (row P i)) + K := by
  classical
  let Q := fun (v : J) i => P i v
  have hrow (i) : 0 ≤ row P i := sum_nonneg (fun v _ => hn i v)
  have hc (i) : entropy P i ≤ K := by
    obtain ⟨S,hsize,hs⟩ := sup i
    have non (v) : 0 ≤ P i v/row P i := div_nonneg (hn ..) (hrow i)
    unfold entropy
    rw [← sum_subset (subset_univ S) (fun v _ hv => by simp [hs v hv])]
    calc
      _ ≤ ∑ _v ∈ S,(1:ℝ) := sum_le_sum fun v _ =>
        (Real.negMulLog_le_one_sub_self (non v)).trans (sub_le_self _ (non v))
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr hsize
  have sumC : (∑ i, row P i*entropy P i) ≤ K := calc
    _ ≤ ∑ i, row P i*K := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hrow i)
    _ ≤ _ := by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right sumP (Nat.cast_nonneg K)
  have col := entropy_chain Q (fun v i => hn i v)
  have cn : 0 ≤ ∑ v, row Q v*entropy Q v := sum_nonneg fun v _ =>
    mul_nonneg (sum_nonneg fun i _ => hn i v) (component_nonneg Q (fun v i => hn i v) v)
  have src := entropy_chain P hn
  rw [sum_comm] at col
  change (∑ v, row Q v*entropy Q v) = (∑ i, ∑ v, Real.negMulLog (P i v)) -
    (∑ v, Real.negMulLog (∑ i, P i v)) at col
  linarith

private lemma marginal_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : Ω → ℤ) (mf : Measurable f) (mg : Measurable g) (J : Finset ℤ)
    (hj : ∀ᵐ x ∂μ, g x ∈ J) (i : ℤ) :
    (∑ v : J, μ.real {x | f x = i ∧ g x = v.val}) = μ.real {x | f x = i} := by
  let E := fun v : J => {x | f x = i ∧ g x = v.val}
  have pair : Set.PairwiseDisjoint (univ : Finset J) E := by
    intro v _ w _ h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h (Subtype.ext (hx.2.symm.trans hy.2))
  change (∑ v, μ.real (E v)) = _
  rw [← measureReal_biUnion_finset pair (fun _ _ => (measurableSet_eq_fun mf measurable_const).inter
    (measurableSet_eq_fun mg measurable_const))]
  apply measureReal_congr
  filter_upwards [hj] with x hx
  apply propext
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,he⟩ := Set.mem_iUnion.mp hv
    exact he.1
  · intro h
    let v : J := ⟨_,hx⟩
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨mem_univ _,h,rfl⟩⟩

private lemma sample_cells {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (mf : Measurable X) {R : ℝ} (hs : ∀ᵐ x ∂μ, |X x| ≤ R) (j : ℕ) :
    dyadicBits (μ.map X) j*Real.log 2 =
      ∑ i : cells R j, Real.negMulLog (μ.real {x | bin (mesh j) (X x) = i.val}) := by
  rw [dyadicBits_of_sample μ mf hs,div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  exact ((cells R j).sum_coe_sort (fun v => Real.negMulLog (μ.real {x | bin (mesh j) (X x) = v}))).symm

private lemma near_bins {h x y : ℝ} (hh : 0 < h) (K : ℕ) (dist : |x-y| ≤ K*h) :
    bin h x ∈ Icc (bin h y-(K:ℤ)) (bin h y+K) := by
  have lr := abs_le.mp dist
  have hi : x/h ≤ y/h + K := by
    apply (div_le_iff₀ hh).mpr
    rw [add_mul,div_mul_cancel₀ _ hh.ne']
    linarith
  have lo : y/h-K ≤ x/h := by
    apply (le_div_iff₀ hh).mpr
    rw [sub_mul,div_mul_cancel₀ _ hh.ne']
    linarith
  exact mem_Icc.mpr ⟨by simpa [bin] using Int.floor_mono lo,by simpa [bin] using Int.floor_mono hi⟩

/-- A source cell of width 2^-j maps into a window of radius K·2^-n.
Consequently the gain in global entropy is bounded by 2K+1 nats for any
translation. No entropy statement about the individual components is used. -/
theorem affine_mesh_upper (ν : Measure ℝ) [IsProbabilityMeasure ν] {R : ℝ} (hs : ∀ᵐ x ∂ν, |x| ≤ R)
    (a c : ℝ) (j n K : ℕ) (hK : |a| * mesh j ≤ K*mesh n) :
    dyadicBits (ν.map (fun x => c+a*x)) n*Real.log 2 ≤ dyadicBits ν j*Real.log 2 + (2*(K:ℝ)+1) := by
  classical
  let Y := fun x : ℝ => c+a*x
  have my : Measurable Y := measurable_const.add (measurable_const.mul measurable_id)
  let R' := |c| + |a| * R
  have sy : ∀ᵐ x ∂ν, |Y x| ≤ R' := hs.mono fun x hx => (abs_add_le ..).trans
    (add_le_add le_rfl (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg a)))
  let I := cells R j
  let J := cells R' n
  let f := fun x : ℝ => bin (mesh j) x
  let g := fun x : ℝ => bin (mesh n) (Y x)
  let P := fun (i : I) (v : J) => ν.real {x | f x = i.val ∧ g x = v.val}
  have mf : Measurable f := (measurable_id.div_const _).floor
  have mg : Measurable g := (my.div_const _).floor
  have roweq (i : I) : row P i = ν.real {x | f x = i.val} :=
    marginal_sum ν f g mf mg J (sy.mono fun _ hx => in_cells R' n hx) _
  have coleq (v : J) : (∑ i, P i v) = ν.real {x | g x = v.val} := by
    simpa only [P,and_comm] using marginal_sum ν g f mg mf I (hs.mono fun _ hx => in_cells R j hx) v.val
  have tot : ∑ i, row P i ≤ 1 := by
    simp_rw [roweq]
    let E := fun i : I => {x | f x = i.val}
    have dis : Set.PairwiseDisjoint (univ : Finset I) E := by
      intro i _ k _ h
      exact Set.disjoint_left.mpr fun x hx hy => h (Subtype.ext (hx.symm.trans hy))
    rw [← measureReal_biUnion_finset dis (fun _ _ => measurableSet_eq_fun mf measurable_const)]
    exact measureReal_le_one
  have hj : 0 < mesh j := by unfold mesh; positivity
  have hn : 0 < mesh n := by unfold mesh; positivity
  let center := fun i : I => c+a*((i.val:ℝ)*mesh j)
  let T := fun i => Icc (bin (mesh n) (center i)-(K:ℤ)) (bin (mesh n) (center i)+K)
  have reach (i : I) (x : ℝ) (hx : f x = i.val) : g x ∈ T i := by
    change ⌊x/mesh j⌋ = i.val at hx
    have lo := Int.floor_le (x/mesh j)
    have hi := Int.lt_floor_add_one (x/mesh j)
    rw [hx,le_div_iff₀ hj] at lo
    rw [hx,div_lt_iff₀ hj] at hi
    have gap : |x-(i.val:ℝ)*mesh j| ≤ mesh j := abs_le.mpr ⟨by linarith,by linarith⟩
    apply near_bins hn
    rw [show Y x-center i = a*(x-i.val*mesh j) by dsimp [Y,center]; ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left gap (abs_nonneg a)).trans hK
  have sup (i : I) : ∃ S : Finset J, S.card ≤ 2*K+1 ∧ ∀ v ∉ S, P i v = 0 := by
    let S := univ.filter fun v : J => v.val ∈ T i
    refine ⟨S,?_,?_⟩
    · calc
        _ ≤ (T i).card := card_le_card_of_injOn Subtype.val (fun _ hv => (mem_filter.mp hv).2) Subtype.val_injective.injOn
        _ = _ := by dsimp [T]; rw [Int.card_Icc]; omega
    · intro v hv
      have empty : {x | f x = i.val ∧ g x = v.val} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun x hx => hv (mem_filter.mpr ⟨mem_univ _,hx.2 ▸ reach i x hx.1⟩)
      simp [P,empty]
  have out := joint_cost P (fun _ _ => measureReal_nonneg) tot (2*K+1) sup
  simp_rw [coleq,roweq] at out
  have base := sample_cells ν id measurable_id hs j
  rw [Measure.map_id] at base
  rw [sample_cells ν Y my sy,base]
  simpa [f,g,Y,I,J] using out

/-- The symmetric comparison used for the finite prefix and its output. It
holds independently of the chosen center even when that center varies by row. -/
theorem affine_mesh_error (ν : Measure ℝ) [IsProbabilityMeasure ν] {R : ℝ} (hs : ∀ᵐ x ∂ν, |x| ≤ R)
    (a c : ℝ) (ha : a ≠ 0) (j n K L : ℕ) (hK : |a| * mesh j ≤ K*mesh n)
    (hL : |a⁻¹| * mesh n ≤ L*mesh j) :
    |dyadicBits (ν.map (fun x => c+a*x)) n*Real.log 2 - dyadicBits ν j*Real.log 2| ≤
      max (2*(K:ℝ)+1) (2*(L:ℝ)+1) := by
  let Y := fun x : ℝ => c+a*x
  let ν' := ν.map Y
  have my : Measurable Y := measurable_const.add (measurable_const.mul measurable_id)
  let inst : IsProbabilityMeasure ν' := (Measure.isProbabilityMeasure_map_iff my.aemeasurable).mpr inferInstance
  have bound : ∀ᵐ y ∂ν', |y| ≤ |c| + |a| * R := by
    apply (ae_map_iff my.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
    filter_upwards [hs] with x hx
    change |c+a*x| ≤ _
    exact (abs_add_le ..).trans (add_le_add le_rfl (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg a)))
  let Z := fun y : ℝ => -(a⁻¹*c)+a⁻¹*y
  have mz : Measurable Z := measurable_const.add (measurable_const.mul measurable_id)
  have back : ν'.map Z = ν := by
    rw [show ν' = ν.map Y from rfl,Measure.map_map mz my]
    have iden : Z ∘ Y = id := by
      funext x
      change -(a⁻¹*c)+a⁻¹*(c+a*x)=x
      field_simp
      ring
    rw [iden,Measure.map_id]
  have lo := affine_mesh_upper ν' bound a⁻¹ (-(a⁻¹*c)) n j L hL
  change dyadicBits (ν'.map Z) j * Real.log 2 ≤ dyadicBits ν' n*Real.log 2 + _ at lo
  rw [back] at lo
  have hi := affine_mesh_upper ν hs a c j n K hK
  change |dyadicBits ν' n*Real.log 2-dyadicBits ν j*Real.log 2| ≤ _
  change dyadicBits ν' n*Real.log 2 ≤ _ at hi
  apply abs_le.mpr
  constructor
  · linarith [le_max_right (2*(K:ℝ)+1) (2*(L:ℝ)+1)]
  · linarith [le_max_left (2*(K:ℝ)+1) (2*(L:ℝ)+1)]

end
end BanajiYu.Components

#print axioms BanajiYu.Components.affine_mesh_upper
#print axioms BanajiYu.Components.affine_mesh_error
