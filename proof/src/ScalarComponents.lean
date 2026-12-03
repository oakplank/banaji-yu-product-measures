import TailInformation
import ComponentEntropy
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Component entropy of the sum of an independent finite prefix and a
scaled tail. Both mesh partitions are the ordinary fixed partitions. -/
namespace BanajiYu.Components
open Finset MeasureTheory BanajiYu.Prefix BanajiYu.TailMass
open scoped ENNReal BigOperators

noncomputable section
variable {Z Ω : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace Ω]

def affineLaw (p : PMF Z) (μ : Measure Ω) (a : Z → ℝ) (s : ℝ) (Y : Ω → ℝ) : Measure ℝ :=
  (p.toMeasure.prod μ).map (fun zw => a zw.1 + s*Y zw.2)

def table (ν : Measure ℝ) (H h : ℝ) (I J : Finset ℤ) (i : I) (j : J) : ℝ :=
  ν.real {x | bin H x = i.val ∧ bin h x = j.val}

private lemma event_meas (H h : ℝ) (i j : ℤ) :
    MeasurableSet {x | bin H x = i ∧ bin h x = j} := by
  have m (r : ℝ) : Measurable (bin r) := (measurable_id.div_const r).floor
  exact (measurableSet_eq_fun (m H) measurable_const).inter (measurableSet_eq_fun (m h) measurable_const)

private lemma affine_mass (p : PMF Z) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Z → ℝ) (s : ℝ) {Y : Ω → ℝ} (hY : Measurable Y) {E : Set ℝ} (hE : MeasurableSet E) :
    (affineLaw p μ a s Y).real E =
      ∑ z, (p z).toReal * μ.real ((fun w => a z + s*Y w) ⁻¹' E) := by
  let f : Z × Ω → ℝ := fun zw => a zw.1 + s*Y zw.2
  have m : Measurable f := ((measurable_of_finite a).comp measurable_fst).add
    (measurable_const.mul (hY.comp measurable_snd))
  rw [Measure.real,affineLaw,Measure.map_apply m hE,Measure.prod_apply (m hE),lintegral_fintype]
  rw [ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (by finiteness) (by finiteness))]
  apply sum_congr rfl
  intro z _
  rw [ENNReal.toReal_mul,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),mul_comm]
  rfl

/-- Each prefix can meet at most 2K+1 coarse bins. Its good submeasure gives
mass at most u to any normalized interval of radius r. The weighted deficit of
the actual coarse components is bounded at the fine mesh h ≤ s*r. -/
theorem affine_deficit (p : PMF Z) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Z → ℝ) {s H h r t u : ℝ} (hs : 0 < s) (hH : 0 < H) (hh : 0 < h)
    (hf : h ≤ s*r) (K : ℕ) {Y : Ω → ℝ} (hY : Measurable Y)
    (radius : ∀ w, |s*Y w| ≤ (K:ℝ)*H) {G : Set Ω} (mG : MeasurableSet G)
    (hu : 0 ≤ u) (cap : ∀ y, μ.real {w | |Y w-y| ≤ r ∧ w ∈ G} ≤ u)
    (ht : 0 < t) (ht1 : t ≤ 1) (I J : Finset ℤ) :
    let P := table (affineLaw p μ a s Y) H h I J
    (∑ i, row P i * max 0 (-Real.log t - entropy P i)) ≤
      (-Real.log t) * (μ.real Gᶜ + (2*(K:ℝ)+1)*u/t) := by
  classical
  let P := table (affineLaw p μ a s Y) H h I J
  let w := fun z => (p z).toReal
  let f := fun z v => a z+s*Y v
  let E (z : Z) (i : I) (j : J) := (f z) ⁻¹' {x | bin H x = i.val ∧ bin h x = j.val}
  have me (z : Z) (i : I) (j : J) : MeasurableSet (E z i j) :=
    (measurable_const.add (measurable_const.mul hY)) (event_meas H h i j)
  have total : ∑ z, w z = 1 := by
    have q : ∑ z, p z = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    unfold w
    rw [← ENNReal.toReal_sum (fun z _ => p.apply_ne_top z),q, ENNReal.toReal_one]
  have hp (i : I) (j : J) : 0 ≤ P i j := measureReal_nonneg
  have pair (i : I) (j : J) : P i j = ∑ z, w z * μ.real (E z i j) :=
    affine_mass p μ a s hY (event_meas ..)
  let g := fun z i j => w z * μ.real (E z i j ∩ G)
  let R (z : Z) := Icc (bin H (a z) - (K:ℤ)) (bin H (a z) + K)
  let S (z : Z) := univ.filter (fun i : I => i.val ∈ R z)
  have count (z : Z) : (S z).card ≤ 2*K+1 := calc
    _ ≤ (R z).card := card_le_card_of_injOn Subtype.val (fun _ hi => (mem_filter.mp hi).2) Subtype.val_injective.injOn
    _ = _ := by dsimp [R]; rw [Int.card_Icc]; omega
  have reach (z : Z) (v : Ω) : bin H (f z v) ∈ R z := by
    have lr := abs_le.mp (radius v)
    have hi : f z v / H ≤ a z/H + K := by
      apply (div_le_iff₀ hH).mpr
      rw [add_mul,div_mul_cancel₀ _ hH.ne']
      dsimp [f]; linarith
    have lo : a z/H - K ≤ f z v / H := by
      apply (le_div_iff₀ hH).mpr
      rw [sub_mul,div_mul_cancel₀ _ hH.ne']
      dsimp [f]; linarith
    exact mem_Icc.mpr ⟨by simpa [bin] using Int.floor_mono lo, by simpa [bin] using Int.floor_mono hi⟩
  have outside (z : Z) (i : I) (j : J) (hi : i ∉ S z) : g z i j = 0 := by
    have he : E z i j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hc : bin H (f z v) = i.val := hv.1
      exact hi (mem_filter.mpr ⟨mem_univ _,hc ▸ reach z v⟩)
    simp [g,he]
  have bounds (z : Z) (i : I) (j : J) : g z i j ≤ w z*u := by
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply (measureReal_mono (s₂ := {v | |Y v-(j.val*h-a z)/s| ≤ r ∧ v ∈ G}) _).trans (cap _)
    rintro v ⟨hv,hgood⟩
    refine ⟨?_,hgood⟩
    have hj : ⌊f z v / h⌋ = j.val := hv.2
    have lo := Int.floor_le (f z v/h)
    have hi := Int.lt_floor_add_one (f z v/h)
    rw [hj,le_div_iff₀ hh] at lo
    rw [hj,div_lt_iff₀ hh] at hi
    dsimp [f] at lo hi
    have eq : Y v-((j.val:ℝ)*h-a z)/s = (a z+s*Y v-j.val*h)/s := by field_simp; ring
    rw [eq,abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_of_nonneg (by linarith)]
    linarith
  have sub (i : I) (j : J) : ∑ z, g z i j ≤ P i j := by
    rw [pair]
    exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) ENNReal.toReal_nonneg)
  have perz (z : Z) : (∑ i, ∑ j, μ.real (E z i j \ G)) ≤ μ.real Gᶜ := by
    let V := fun q : I × J => E z q.1 q.2 \ G
    have hd : Set.PairwiseDisjoint (univ : Finset (I × J)) V := by
      intro q _ v _ hne
      apply Set.disjoint_left.mpr
      rintro x ⟨hq,_⟩ ⟨hv,_⟩
      apply hne
      exact Prod.ext (Subtype.ext (hq.1.symm.trans hv.1)) (Subtype.ext (hq.2.symm.trans hv.2))
    calc
      _ = ∑ q, μ.real (V q) := (Fintype.sum_prod_type _).symm
      _ = μ.real (⋃ q ∈ (univ : Finset (I × J)), V q) :=
        (measureReal_biUnion_finset hd (fun q _ => (me ..).diff mG)).symm
      _ ≤ _ := measureReal_mono (Set.iUnion_subset fun q => Set.iUnion_subset fun _ => fun _ hx => hx.2)
  have lost : (∑ i, ∑ j, (P i j - ∑ z, g z i j)) ≤ μ.real Gᶜ := by
    have calcE (i : I) (j : J) : P i j - ∑ z, g z i j = ∑ z, w z * μ.real (E z i j \ G) := by
      rw [pair,← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      dsimp only [g]
      rw [← mul_sub]
      congr 1
      linarith [measureReal_inter_add_sdiff (μ := μ) (s := E z i j) mG]
    simp_rw [calcE]
    calc
      _ = ∑ z, w z * (∑ i, ∑ j, μ.real (E z i j \ G)) := by
        simp_rw [mul_sum]
        simp_rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset Z))]
        rw [sum_comm]
      _ ≤ ∑ z, w z * μ.real Gᶜ := sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (perz z) ENNReal.toReal_nonneg)
      _ = _ := by rw [← sum_mul,total,one_mul]
  have hm := heavy_mass P hp g w (fun _ => ENNReal.toReal_nonneg) total S (2*K+1) count
    outside hu ht bounds sub lost
  push_cast at hm
  have hL := neg_nonneg.mpr (Real.log_nonpos ht.le ht1)
  calc
    _ ≤ ∑ i, (-Real.log t) * ∑ j ∈ heavy P t i, P i j :=
      sum_le_sum (fun i _ => row_deficit P hp ht ht1 i)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hL

/-- A finite-scale component estimate with no hypothesis about component entropy
or a tail having any dimension. All quantities on the right come from the digits. -/
theorem series_deficit {D : ℕ → Type*} [∀ j, Fintype (D j)] [∀ j, MeasurableSpace (D j)]
    [∀ j, MeasurableSingletonClass (D j)]
    (p₀ : PMF Z) (a : Z → ℝ) {s H h t b M B c : ℝ}
    (hs : 0 < s) (hH : 0 < H) (hh : 0 < h) (hb : 0 < b) (hlt : b < 1)
    (hM : 0 ≤ M) (K L : ℕ) (hK : M/(1-b)+1 ≤ K) (hL : s*(M/(1-b)) ≤ L*H)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (hd : ∀ j a, |d j a| ≤ M) (hi : ∀ j a, info b (d j) (p j) a ≤ B)
    (hc : 0 < c) (k : ℕ) (hf : h ≤ s*b^k) (ht : 0 < t) (ht1 : t ≤ 1) (I J : Finset ℤ) :
    let Y := fun w : (j : ℕ) → D j => ∑' j, b^j*d j (w j)
    let P := table (affineLaw p₀ (digitMeasure p) a s Y) H h I J
    (∑ i, row P i * max 0 (-Real.log t - entropy P i)) ≤
      (-Real.log t) * (k*(B/2)^2/c^2 + (2*(L:ℝ)+1)*
        (Real.exp (c-∑ j ∈ range k, binEntropy b (d j) (p j))*(2*(K:ℝ)+1)^k)/t) := by
  let Y := fun w : (j : ℕ) → D j => ∑' j, b^j*d j (w j)
  have mY : Measurable Y := Measurable.tsum fun j => measurable_const.mul
    ((measurable_of_finite (d j)).comp (measurable_pi_apply j))
  obtain ⟨G,mG,err,cap⟩ := smooth_series hb hlt hM K hK d p hd hi hc k
  have radius (w) : |s*Y w| ≤ (L:ℝ)*H := by
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (DyadicEntropy.scalar_tail_bounds hb.le hlt hM
      (fun j => d j (w j)) (fun j => hd j _) 0).1 hs.le).trans hL
  exact (affine_deficit p₀ (digitMeasure p) a hs hH hh hf L mY radius mG
    (by positivity) cap ht ht1 I J).trans (mul_le_mul_of_nonneg_left
      (add_le_add err le_rfl) (neg_nonneg.mpr (Real.log_nonpos ht.le ht1)))

end
end BanajiYu.Components

#print axioms BanajiYu.Components.affine_deficit
#print axioms BanajiYu.Components.series_deficit
