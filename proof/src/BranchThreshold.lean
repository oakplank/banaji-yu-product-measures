import FiberLaw
import FourierSmallBall
import Mathlib.Algebra.Order.Chebyshev

/-! Finite branch loss under the actual type/residue/bucket/rank labelling,
and a small-support estimate from the original Fourier correlation dimension. -/
namespace BanajiYu.Signed.Threshold
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] (S : System ι) (q : ℕ) {n : ℕ}
def key (w : Word ι n) := (kind w,cell S w % (q:ℤ),(cellWords S w).card.log2)

def group (w : Word ι n) : Finset (Word ι n) := by
  classical
  exact univ.filter (fun z => key S q z = key S q w)

def occupied (w : Word ι n) := (group S q w).image (cell S)

def low (t : Word ι 2) (w : Word ι n) (J : ℕ) : Finset (Word ι n) := by
  classical
  exact (group S q w).filter (fun z => Fintype.card (Choice S q (⟨t,z⟩ : Rule ι n)) ≤ J)

private theorem key_cell {a b : Word ι n} (ht : kind a = kind b) (hc : cell S a = cell S b) :
    key S q a = key S q b := by
  have hs : cellWords S a = cellWords S b := by
    classical
    ext v
    simp only [cellWords,mem_filter,ht,hc]
  simp only [key,ht,hc,hs]

theorem rank_lt (w : Word ι n) : rank S w < (cellWords S w).card := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (filter_subset _ _)).2
  exact ⟨w,by simp [cellWords],by simp⟩

/-- Conditional on this group the word identities have equal probabilities.
In division-free form, at most a fraction 2J/C has branching at most J. -/
theorem low_branch_fraction (t : Word ι 2) (w : Word ι n) (J : ℕ) :
    (occupied S q w).card * (low S q t w J).card ≤ 2*J*(group S q w).card := by
  classical
  let G := group S q w
  let B := low S q t w J
  let C := occupied S q w
  let M := 2^(cellWords S w).card.log2
  have hkey {z : Word ι n} (hz : z ∈ G) : key S q z = key S q w := (mem_filter.mp hz).2
  have bucket {z : Word ι n} (hz : z ∈ G) :
      (cellWords S z).card.log2 = (cellWords S w).card.log2 := congrArg (·.2.2) (hkey hz)
  have lower {z : Word ι n} (hz : z ∈ G) : M ≤ (cellWords S z).card := by
    change 2^_ ≤ _
    rw [← bucket hz]
    exact Nat.log2_self_le (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt (rank_lt S z)))
  have upper {z : Word ι n} (hz : z ∈ G) : rank S z < 2*M := by
    have h := @Nat.lt_log2_self (cellWords S z).card
    rw [bucket hz,pow_succ,Nat.mul_comm] at h
    exact (rank_lt S z).trans h
  have fullcell {z : Word ι n} (hz : z ∈ G) :
      G.filter (fun a => cell S a = cell S z) = cellWords S z := by
    ext a
    constructor
    · intro ha
      obtain ⟨hG,hc⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst ((hkey hG).trans (hkey hz).symm),hc⟩
    · intro ha
      obtain ⟨_,ht,hc⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(key_cell S q ht hc).trans (hkey hz)⟩,hc⟩
  have hpop : C.card*M ≤ G.card := by
    calc
      _ = ∑ _ ∈ C,M := by simp
      _ ≤ ∑ k ∈ C,(G.filter (fun z => cell S z = k)).card := by
        apply sum_le_sum
        intro k hk
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
        rw [fullcell hz]
        exact lower hz
      _ = _ := (card_eq_sum_card_image (cell S) G).symm
  have bounded : (B : Set (Word ι n)).MapsTo (rank S) (Finset.range (2*M)) := by
    intro z hz
    exact mem_range.mpr (upper (mem_filter.mp hz).1)
  have hbad : B.card ≤ 2*M*J := by
    calc
      _ = ∑ j ∈ range (2*M),(B.filter (fun z => rank S z = j)).card :=
        card_eq_sum_card_fiberwise bounded
      _ ≤ ∑ _ ∈ range (2*M),J := by
        apply sum_le_sum
        intro j _
        let F := B.filter (fun z => rank S z = j)
        rcases F.eq_empty_or_nonempty with he|⟨z,hz⟩
        · simp [← show F = B.filter _ from rfl,he]
        · have hz' := mem_filter.mp hz
          have hbz := mem_filter.mp hz'.1
          let U := univ.filter (fun a : Word ι n => label S q a = label S q z)
          have sub : F ⊆ U := by
            intro a ha
            obtain ⟨ha,hr⟩ := mem_filter.mp ha
            have hk := (hkey (mem_filter.mp ha).1).trans (hkey hbz.1).symm
            have h₁ := congrArg Prod.fst hk
            have h₂ := congrArg (·.2.1) hk
            have h₃ := congrArg (·.2.2) hk
            exact mem_filter.mpr ⟨mem_univ _,by
              change kind a = kind z at h₁
              change cell S a % (q:ℤ) = cell S z % (q:ℤ) at h₂
              change (cellWords S a).card.log2 = (cellWords S z).card.log2 at h₃
              simp only [label,h₁,h₂,h₃,hr.trans hz'.2.symm]⟩
          have cardU : U.card = Fintype.card (Choice S q (⟨t,z⟩ : Rule ι n)) := by
            exact (Fintype.card_subtype _).symm
          exact (Finset.card_le_card sub).trans (cardU.trans_le hbz.2)
      _ = _ := by simp
  calc
    _ ≤ C.card*(2*M*J) := Nat.mul_le_mul_left _ hbad
    _ = 2*J*(C.card*M) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hpop

/-- Every Borel cover can first be disjointified by assigning the least
covering index. A common upper bound on pair distances stays valid. -/
theorem small_cover {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (B : Fin k → Set ℝ) (meas : ∀ i, MeasurableSet (B i))
    (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (close : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, |x-y| < r) :
    (μ.real (⋃ i,B i))^2 ≤ k*(differenceLaw μ).real (Metric.ball 0 r) := by
  classical
  let box (i : Fin k) := (B i) ×ˢ (B i)
  have mb (i) : MeasurableSet (box i) := (meas i).prod (meas i)
  have db : Pairwise (fun i j => Disjoint (box i) (box j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun p hi hj => Set.disjoint_left.mp (disj hij) hi.1 hj.1
  have contained : (⋃ i,box i) ⊆ (fun p : ℝ × ℝ => p.1-p.2) ⁻¹' Metric.ball 0 r := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    simpa [Real.dist_eq] using close i p.1 hi.1 p.2 hi.2
  have eq (i) : (μ.prod μ).real (box i) = (μ.real (B i))^2 := by
    simp [box,measureReal_def,Measure.prod_prod,pow_two,ENNReal.toReal_mul]
  have lim := measureReal_mono (μ := μ.prod μ) contained
  rw [measureReal_iUnion_fintype db mb] at lim
  simp_rw [eq] at lim
  rw [measureReal_iUnion_fintype disj meas]
  calc
    _ ≤ ((univ : Finset (Fin k)).card : ℝ)* ∑ i,(μ.real (B i))^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      simp only [card_univ,Fintype.card_fin]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
      simpa [differenceLaw,measureReal_def,Measure.map_apply (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1-p.2)) measurableSet_ball] using lim

/-- A finite cover by short sets, allowing arbitrarily overlapping cells.
The exponent s is exactly the exponent taken below the input correlation dimension. -/
theorem covers_of_correlation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) (hκ : s < lowerCorrelationDimension μ) :
    ∃ C > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r > 0, r ≤ r₀ → ∀ (k : ℕ) (B : Fin k → Set ℝ),
      (∀ i, MeasurableSet (B i)) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, |x-y| < r) →
      (μ.real (⋃ i,B i))^2 ≤ (k:ℝ)*(C*r^s) := by
  obtain ⟨C,hC,r₀,hr₀,h⟩ := close_pair_growth_of_lt_correlationDimension μ hs hκ
  refine ⟨C,hC,r₀,hr₀,?_⟩
  intro r hr hr' k B mb diam
  have md (i) : MeasurableSet (disjointed B i) := by
    rw [disjointed_eq_inter_compl]
    exact (mb i).inter (MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => (mb j).compl)))
  have e := small_cover μ r (disjointed B) md (disjoint_disjointed B)
    (fun i x hx y hy => diam i x (disjointed_subset B i hx) y (disjointed_subset B i hy))
  rw [iUnion_disjointed] at e
  exact e.trans (mul_le_mul_of_nonneg_left (h r hr hr') (Nat.cast_nonneg k))

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.low_branch_fraction
#print axioms BanajiYu.Signed.Threshold.small_cover
#print axioms BanajiYu.Signed.Threshold.covers_of_correlation
