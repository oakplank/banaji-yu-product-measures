import CoupledPrefix

/-! Restrict a scalar random series by the actual coarse-bin masses of its digits.
The digits on each fixed environment are independent. Coincident translations
contribute to the same bin before its mass is used. No separation is required. -/
namespace BanajiYu.TailMass
open Finset MeasureTheory BanajiYu.Prefix
open scoped ENNReal BigOperators
noncomputable section

variable {A : Type*} [Fintype A]

def bin (b x : ℝ) : ℤ := ⌊x / b⌋

def binMass (b : ℝ) (d : A → ℝ) (p : PMF A) (i : ℤ) : ℝ :=
  ∑ a ∈ univ.filter (fun a => bin b (d a) = i), (p a).toReal

def tilt (b : ℝ) (d : A → ℝ) (p : PMF A) (a : A) : ℝ :=
  (p a).toReal / binMass b d p (bin b (d a))

private lemma bn (b : ℝ) (d : A → ℝ) (p : PMF A) (i : ℤ) :
    0 ≤ binMass b d p i := sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)

private lemma tn (b : ℝ) (d : A → ℝ) (p : PMF A) (a : A) :
    0 ≤ tilt b d p a := div_nonneg ENNReal.toReal_nonneg (bn ..)

private lemma bin_ge_atom (b : ℝ) (d : A → ℝ) (p : PMF A) (a : A) :
    (p a).toReal ≤ binMass b d p (bin b (d a)) := by
  classical
  apply single_le_sum (fun _ _ => ENNReal.toReal_nonneg)
  simp

/-- On a closed interval of radius K times the bin width, the tilted weights
sum to at most 2K+1. Inside each occupied bin their sum is exactly one. -/
theorem single_window {b : ℝ} (hb : 0 < b) (K : ℕ) (d : A → ℝ) (p : PMF A) (y : ℝ) :
    (∑ a, if |d a - y| ≤ (K:ℝ)*b then tilt b d p a else 0) ≤ 2*(K:ℝ)+1 := by
  classical
  let G := univ.filter (fun a => |d a - y| ≤ (K:ℝ)*b)
  let f := fun a => bin b (d a)
  let C := Icc (bin b y - (K:ℤ)) (bin b y + K)
  have into : (↑G : Set A).MapsTo f C := by
    intro a ha
    obtain ⟨l,r⟩ := abs_le.mp (mem_filter.mp ha).2
    have lo : y/b-K ≤ d a/b := by
      apply (le_div_iff₀ hb).2
      rw [sub_mul, div_mul_cancel₀ _ hb.ne']
      linarith
    have hi : d a/b ≤ y/b+K := by
      apply (div_le_iff₀ hb).2
      rw [add_mul, div_mul_cancel₀ _ hb.ne']
      linarith
    exact mem_Icc.mpr ⟨by simpa [f,bin] using Int.floor_mono lo,
      by simpa [f,bin] using Int.floor_mono hi⟩
  have row (i : ℤ) : (∑ a ∈ G.filter (fun a => f a = i), tilt b d p a) ≤ 1 := by
    let F := univ.filter (fun a => f a = i)
    have sub : G.filter (fun a => f a = i) ⊆ F :=
      fun a ha => mem_filter.mpr ⟨mem_univ a,(mem_filter.mp ha).2⟩
    calc
      _ ≤ ∑ a ∈ F, tilt b d p a := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => tn ..)
      _ = (∑ a ∈ F, (p a).toReal) / binMass b d p i := by
        rw [sum_div]
        exact sum_congr rfl fun a ha => by simp only [tilt, show bin b (d a) = i from (mem_filter.mp ha).2]
      _ ≤ 1 := by
        change binMass b d p i / binMass b d p i ≤ 1
        by_cases h : binMass b d p i = 0 <;> simp [h]
  calc
    _ = ∑ a ∈ G, tilt b d p a := (sum_filter _ _).symm
    _ = ∑ i ∈ C, ∑ a ∈ G.filter (fun a => f a = i), tilt b d p a :=
      (sum_fiberwise_of_maps_to into _).symm
    _ ≤ ∑ _i ∈ C, (1:ℝ) := sum_le_sum (fun i _ => row i)
    _ = _ := by
      have hnat : (bin b y + (K:ℤ) + 1 - (bin b y - K)).toNat = 2*K+1 := by omega
      simp only [C, sum_const, nsmul_eq_mul, mul_one, Int.card_Icc, hnat]
      push_cast
      ring

variable {D : ℕ → Type*} [∀ j, Fintype (D j)]

abbrev Word (D : ℕ → Type*) (k : ℕ) := (i : Fin k) → D i

def binProduct (b : ℝ) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    {k : ℕ} (w : Word D k) : ℝ := ∏ i : Fin k, binMass b (d i) (p i) (bin b (d i (w i)))

private def weight (b : ℝ) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    {k : ℕ} (w : Word D k) : ℝ := ∏ i : Fin k, tilt b (d i) (p i) (w i)

private lemma weight_nonneg (b : ℝ) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    {k : ℕ} (w : Word D k) : 0 ≤ weight b d p w := prod_nonneg (fun _ _ => tn ..)

private lemma weighted_identity (b : ℝ) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    {k : ℕ} (w : Word D k) :
    (wordLaw (fun i : Fin k => p i) w).toReal = binProduct b d p w * weight b d p w := by
  rw [wordLaw_apply,ENNReal.toReal_prod,binProduct,weight,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : binMass b (d i) (p i) (bin b (d i (w i))) = 0
  · have hz := bin_ge_atom b (d i) (p i) (w i)
    rw [h] at hz
    simp [tilt,h,le_antisymm hz ENNReal.toReal_nonneg]
  · unfold tilt
    field_simp

/-- A uniform bound over target centers for the tilted law of the actual prefix. -/
theorem tilted_window {b : ℝ} (hb : 0 < b) (K : ℕ)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (hd : ∀ j a, |d j a| ≤ (K:ℝ)*(1-b)) (k : ℕ) (y : ℝ) :
    (∑ w : Word D k, if |prefixValue b d k w - y| ≤ K*b^k then weight b d p w else 0) ≤
      (2*(K:ℝ)+1)^k := by
  classical
  induction k with
  | zero =>
    simp only [Finset.univ_unique, Finset.sum_singleton, weight, Fin.prod_univ_zero, pow_zero]
    split <;> norm_num
  | succ k ih =>
    let F (w : Word D (k+1)) := if |prefixValue b d (k+1) w-y| ≤ K*b^(k+1) then weight b d p w else 0
    let E := Fin.snocEquiv (fun i : Fin (k+1) => D i)
    have rows : (∑ w, F w) = ∑ w : Word D k, ∑ a : D k, F (Fin.snoc (α := fun i : Fin (k+1) => D i) w a) := by
      rw [← E.sum_comp F, Fintype.sum_prod_type, sum_comm]
      rfl
    have hf (w : Word D k) (a : D k) :
        F (Fin.snoc (α := fun i : Fin (k+1) => D i) w a) =
          if |prefixValue b d k w + b^k*d k a-y| ≤ K*b^(k+1)
          then weight b d p w * tilt b (d k) (p k) a else 0 := by
      simp only [F, prefixValue, weight, Fin.sum_univ_castSucc (n := k), Fin.prod_univ_castSucc (n := k),
        Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
      rfl
    have bk : 0 < b^k := pow_pos hb _
    have row (w : Word D k) :
        (∑ a : D k, F (Fin.snoc (α := fun i : Fin (k+1) => D i) w a)) ≤
          (if |prefixValue b d k w-y| ≤ K*b^k then weight b d p w else 0)*(2*(K:ℝ)+1) := by
      simp_rw [hf]
      let x := prefixValue b d k w
      let z := (y-x)/b^k
      have recenter (a : D k) : x+b^k*d k a-y = b^k*(d k a-z) := by
        dsimp [z]; field_simp [bk.ne']; ring
      have hits (a : D k) : |x+b^k*d k a-y| ≤ K*b^(k+1) ↔ |d k a-z| ≤ K*b := by
        rw [recenter,abs_mul,abs_of_pos bk,pow_succ]
        rw [show (K:ℝ)*(b^k*b) = b^k*(K*b) by ring, mul_le_mul_iff_right₀ bk]
      by_cases h : |x-y| ≤ K*b^k
      · change (∑ a, if |x+_ -y| ≤ _ then _ else _) ≤ (if |x-y| ≤ _ then _ else _)*_
        simp only [hits,ite_eq_left h,← mul_ite_zero]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (single_window hb K (d k) (p k) z) (weight_nonneg ..)
      · have miss (a : D k) : ¬ |x+b^k*d k a-y| ≤ K*b^(k+1) := by
          intro ht
          apply h
          have s := abs_sub_le (x-y) (x+b^k*d k a-y) 0
          rw [sub_zero, sub_zero, show x-y-(x+b^k*d k a-y) = -(b^k*d k a) by ring,
            abs_neg,abs_mul,abs_of_pos bk] at s
          have hmul := mul_le_mul_of_nonneg_left (hd k a) bk.le
          rw [pow_succ] at ht
          linarith
        change (∑ a, if |x+_ -y| ≤ _ then _ else _) ≤ (if |x-y| ≤ _ then _ else _)*_
        simp [h,miss]
    change (∑ w, F w) ≤ _
    rw [rows]
    calc
      _ ≤ _ := sum_le_sum (fun w _ => row w)
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by positivity)

/-- The original word probabilities of all retained prefixes reaching one window.
The threshold is imposed on the sample, and the conclusion holds at every center. -/
theorem restricted_prefix {b : ℝ} (hb : 0 < b) (K : ℕ)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (hd : ∀ j a, |d j a| ≤ (K:ℝ)*(1-b)) (k : ℕ) (y v : ℝ) (hv : 0 ≤ v) :
    (∑ w : Word D k, if |prefixValue b d k w - y| ≤ K*b^k ∧ binProduct b d p w ≤ v
      then (wordLaw (fun i : Fin k => p i) w).toReal else 0) ≤ v*(2*(K:ℝ)+1)^k := by
  classical
  calc
    _ ≤ ∑ w : Word D k, v*(if |prefixValue b d k w-y| ≤ K*b^k then weight b d p w else 0) := by
      apply sum_le_sum
      intro w _
      by_cases h : |prefixValue b d k w-y| ≤ K*b^k
      · simp only [h,true_and,ite_true]
        split
        · rename_i hprod
          rw [weighted_identity b d]
          exact mul_le_mul_of_nonneg_right hprod (weight_nonneg ..)
        · exact mul_nonneg hv (weight_nonneg ..)
      · simp [h]
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (tilted_window hb K d p hd k y) hv

variable [∀ j, MeasurableSpace (D j)] [∀ j, MeasurableSingletonClass (D j)]

/-- The bound applies to the infinite physical code on its original probability
space, after restricting to small bin-probability products. No cut tail needs
to lie inside a predetermined cell. -/
theorem restricted_series {b M : ℝ} (hb : 0 < b) (hb' : b < 1) (hM : 0 ≤ M)
    (K : ℕ) (hK : M/(1-b)+1 ≤ K)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (hd : ∀ j a, |d j a| ≤ M) (k : ℕ) (y v : ℝ) (hv : 0 ≤ v) :
    (digitMeasure p).real {w | |(∑' j : ℕ, b^j*d j (w j))-y| ≤ b^k ∧
      binProduct b d p (fun i : Fin k => w i) ≤ v} ≤ v*(2*(K:ℝ)+1)^k := by
  classical
  let W : ((j : ℕ) → D j) → Word D k := fun w i => w i
  let S := {w : Word D k | |prefixValue b d k w-y| ≤ K*b^k ∧ binProduct b d p w ≤ v}
  have hS : MeasurableSet S := S.toFinite.measurableSet
  have measW : Measurable W := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hsub : {w | |(∑' j : ℕ, b^j*d j (w j))-y| ≤ b^k ∧
      binProduct b d p (W w) ≤ v} ⊆ W ⁻¹' S := by
    rintro w ⟨hwin,hv'⟩
    refine ⟨?_,hv'⟩
    have ht := (DyadicEntropy.scalar_tail_bounds hb.le hb' hM (fun j => d j (w j))
      (fun j => hd j _) k).2.2
    rw [← Fin.sum_univ_eq_sum_range] at ht
    let x := ∑' j : ℕ, b^j*d j (w j)
    change |x-prefixValue b d k (W w)| ≤ _ at ht
    change |x-y| ≤ b^k at hwin
    have tri := abs_sub_le (prefixValue b d k (W w)) x y
    rw [abs_sub_comm _ x] at tri
    calc
      _ ≤ (M/(1-b)+1)*b^k := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (pow_nonneg hb.le _)
  have hMW : (digitMeasure p).real (W ⁻¹' S) =
      (∑ w : Word D k, if w ∈ S then (wordLaw (fun i : Fin k => p i) w).toReal else 0) := by
    rw [Measure.real, ← Measure.map_apply measW hS,
      show (digitMeasure p).map W = _ from first_word_measure p k, PMF.toMeasure_apply_fintype]
    rw [ENNReal.toReal_sum (fun w _ => by
      by_cases h : w ∈ S
      · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top _ _
      · simp [Set.indicator,h])]
    apply sum_congr rfl
    intro w _
    by_cases h : w ∈ S <;> simp [h, Set.indicator]
  have bd : M ≤ (K:ℝ)*(1-b) := (div_le_iff₀ (sub_pos.mpr hb')).mp (by linarith)
  exact (measureReal_mono hsub).trans (hMW.le.trans
    (restricted_prefix hb K d p (fun j a => (hd j a).trans bd) k y v hv))

end
end BanajiYu.TailMass

#print axioms BanajiYu.TailMass.single_window
#print axioms BanajiYu.TailMass.tilted_window
#print axioms BanajiYu.TailMass.restricted_prefix
#print axioms BanajiYu.TailMass.restricted_series
