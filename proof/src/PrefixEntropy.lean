import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Fine dyadic entropy of the projected prefix measure, conditional on one path.
The finite digit spaces can change at every stride. Zero weights are allowed. -/

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace BanajiYu.Prefix

noncomputable section

/-- One term of Shannon entropy in natural units, with zero contribution at zero. -/
def summand (p : ℝ≥0∞) : ℝ := p.toReal * (-Real.log p.toReal)

/-- Shannon entropy in nats. All uses here involve finitely supported laws. -/
def nats {α : Type*} (p : PMF α) : ℝ := ∑' a, summand (p a)

/-- The left-closed, right-open dyadic cell index on the real line. -/
def cell (l : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ) ^ l * x⌋

/-- Shannon entropy in bits of the actual dyadic cell masses of a finite atomic measure. -/
def dyadicBits (μ : Measure ℝ) (l : ℕ) : ℝ :=
  (∑' k : ℤ, summand ((μ.map (cell l)) {k})) / Real.log 2

private theorem measurable_cell (l : ℕ) : Measurable (cell l) := by
  unfold cell
  fun_prop

theorem dyadicBits_eq_cellLaw (p : PMF ℝ) (l : ℕ) :
    dyadicBits p.toMeasure l = nats (p.map (cell l)) / Real.log 2 := by
  simp only [dyadicBits, nats, PMF.toMeasure_map _ p (measurable_cell l),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- An injective finite pushforward preserves all entropy, including unequal weights. -/
theorem nats_map_injective {α β : Type*} [Fintype α] (p : PMF α)
    (f : α → β) (hf : Function.Injective f) : nats (p.map f) = nats p := by
  classical
  have onImage (a : α) : (p.map f) (f a) = p a := by
    simp [PMF.map_apply, hf.eq_iff, tsum_fintype]
  have offImage {b : β} (hb : b ∉ Set.range f) : (p.map f) b = 0 := by
    have hne (a : α) : b ≠ f a := fun h => hb ⟨a, h.symm⟩
    simp [PMF.map_apply, hne]
  have hs : Function.support (fun b => summand ((p.map f) b)) ⊆ Set.range f := by
    intro b h
    by_contra hnot
    exact h (by simp [offImage hnot, summand])
  unfold nats
  rw [← hf.tsum_eq hs]
  simp only [onImage]

/-- A separation equal to a cell width suffices, including at negative cell boundaries. -/
theorem cell_injective_of_gap {W : Type*} (x : W → ℝ) (l : ℕ)
    (gap : ∀ a b, a ≠ b → ((2 : ℝ) ^ l)⁻¹ ≤ |x a - x b|) :
    Function.Injective (cell l ∘ x) := by
  intro a b he
  by_contra hne
  let c : ℝ := 2 ^ l
  have hc : 0 < c := by dsimp [c]; positivity
  change ⌊c * x a⌋ = ⌊c * x b⌋ at he
  have hlo := Int.floor_le (c * x a)
  have hhi := Int.lt_floor_add_one (c * x a)
  rw [he] at hlo hhi
  have hsmall : |c * x a - c * x b| < 1 := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith [Int.floor_le (c * x b), Int.lt_floor_add_one (c * x b)]
  rw [← mul_sub, abs_mul, abs_of_pos hc] at hsmall
  have hge := mul_le_mul_of_nonneg_left (gap a b hne) hc.le
  change c * c⁻¹ ≤ _ at hge
  rw [mul_inv_cancel₀ hc.ne'] at hge
  linarith

section Product

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- The independent finite word law, built from its per-position probability masses. -/
def wordLaw (p : (i : ι) → PMF (A i)) : PMF ((i : ι) → A i) := by
  classical
  refine PMF.ofFintype (fun w => ∏ i, p i (w i)) ?_
  rw [← Fintype.prod_sum]
  have total (i : ι) : ∑ a, p i a = 1 := by
    simpa only [tsum_fintype] using (p i).tsum_coe
  simp [total]

@[simp] theorem wordLaw_apply (p : (i : ι) → PMF (A i)) (w : (i : ι) → A i) :
    wordLaw p w = ∏ i, p i (w i) := rfl

/-- The expectation of a single-coordinate observable in a finite product law. -/
private theorem marginal_sum [DecidableEq ι] (r g : (i : ι) → A i → ℝ)
    (hz : ∀ i, ∑ a, r i a = 1) (j : ι) :
    (∑ w : (i : ι) → A i, (∏ i, r i (w i)) * g j (w j)) = ∑ a, r j a * g j a := by
  classical
  let h (i : ι) (a : A i) := r i a * (if i = j then g i a else 1)
  have prodTerm (w : (i : ι) → A i) :
      ∏ i, h i (w i) = (∏ i, r i (w i)) * g j (w j) := by
    simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [← prodTerm]
  rw [← Fintype.prod_sum]
  have total (i : ι) : (∑ a, h i a) = if i = j then (∑ a, r i a * g i a) else 1 := by
    by_cases he : i = j <;> simp [h, he, hz]
  simp only [total, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem nats_wordLaw (p : (i : ι) → PMF (A i)) :
    nats (wordLaw p) = ∑ i, nats (p i) := by
  classical
  let r (i : ι) (a : A i) := (p i a).toReal
  let g (i : ι) (a : A i) := -Real.log (r i a)
  have hz (i : ι) : ∑ a, r i a = 1 := by
    change ∑ a, (p i a).toReal = 1
    have hs : ∑ a, p i a = 1 := by simpa only [tsum_fintype] using (p i).tsum_coe
    rw [← ENNReal.toReal_sum (fun a _ => (p i).apply_ne_top a), hs, ENNReal.toReal_one]
  have split (w : (i : ι) → A i) :
      summand (wordLaw p w) = ∑ j, (∏ i, r i (w i)) * g j (w j) := by
    simp only [summand, wordLaw_apply, ENNReal.toReal_prod]
    change (∏ i, r i (w i)) * (-Real.log (∏ i, r i (w i))) = _
    by_cases hn : ∀ i, r i (w i) ≠ 0
    · rw [Real.log_prod (fun i _ => hn i), ← Finset.sum_neg_distrib, Finset.mul_sum]
    · obtain ⟨i, hi⟩ := not_forall.mp hn
      have hzero : (∏ j, r j (w j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (not_ne_iff.mp hi)
      simp [hzero]
  simp only [nats, tsum_fintype, split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact marginal_sum r g hz j

theorem nats_uniform (α : Type*) [Fintype α] [Nonempty α] :
    nats (PMF.uniformOfFintype α) = Real.log (Fintype.card α) := by
  have hp : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [nats, summand, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Real.log_inv,
    tsum_fintype, hp]

end Product

variable {A : ℕ → Type*} [∀ j, Fintype (A j)]

/-- The actual truncated similarity coding map. The scalar digit can itself be
a projection of a tuple, with its initial age and orientation already applied. -/
def prefixValue (b : ℝ) (digit : (j : ℕ) → A j → ℝ) (m : ℕ)
    (w : (j : Fin m) → A j) : ℝ := ∑ j : Fin m, b ^ (j : ℕ) * digit j (w j)

def prefixLaw (b : ℝ) (digit : (j : ℕ) → A j → ℝ) (p : (j : ℕ) → PMF (A j))
    (m : ℕ) : PMF ℝ :=
  (wordLaw (ι := Fin m) (fun j => p j)).map (prefixValue b digit m)

/-- Finite identity for a fixed path. The hypothesis refers to translations in ℝ.
The conclusion uses the Borel measure of the projected independent prefix word. -/
theorem fine_dyadic_entropy (b : ℝ) (digit : (j : ℕ) → A j → ℝ)
    (p : (j : ℕ) → PMF (A j)) (m l : ℕ)
    (gap : ∀ u v, u ≠ v →
      ((2 : ℝ) ^ l)⁻¹ ≤ |prefixValue b digit m u - prefixValue b digit m v|) :
    dyadicBits (prefixLaw b digit p m).toMeasure l =
      (∑ j ∈ range m, nats (p j)) / Real.log 2 := by
  rw [dyadicBits_eq_cellLaw, prefixLaw, PMF.map_comp,
    nats_map_injective _ _ (cell_injective_of_gap _ _ gap), nats_wordLaw]
  rw [Fin.sum_univ_eq_sum_range (fun j => nats (p j)) m]

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.dyadicBits_eq_cellLaw
#print axioms BanajiYu.Prefix.nats_map_injective
#print axioms BanajiYu.Prefix.cell_injective_of_gap
#print axioms BanajiYu.Prefix.wordLaw_apply
#print axioms BanajiYu.Prefix.nats_wordLaw
#print axioms BanajiYu.Prefix.nats_uniform
#print axioms BanajiYu.Prefix.fine_dyadic_entropy
