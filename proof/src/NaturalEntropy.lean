import ScalarDimension
import Mathlib.Probability.Distributions.Uniform

/-! The natural-scale shortcut. If each cell contains at most M equiprobable
histories, merging histories loses at most log M nats. -/
namespace BanajiYu.Signed
open Finset Filter MeasureTheory Prefix
open scoped ENNReal Topology BigOperators

noncomputable section

def multiplicity {α β : Type*} [Fintype α] (f : α → β) (b : β) : ℕ := by
  classical
  exact (univ.filter (fun a => f a = b)).card

theorem uniform_loss {α β : Type*} [Fintype α] [Nonempty α] (f : α → β)
    (M : ℕ) (hM : 0 < M) (bound : ∀ b, multiplicity f b ≤ M) :
    Real.log (Fintype.card α) - Real.log M ≤
      Prefix.nats ((PMF.uniformOfFintype α).map f) := by
  classical
  let p := (PMF.uniformOfFintype α).map f
  let B := univ.image f
  let N : ℝ := Fintype.card α
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have value (b : β) : p b = (multiplicity f b : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    simp only [p, PMF.map_apply,tsum_fintype,PMF.uniformOfFintype_apply]
    simp only [show ∀ a, (b = f a) ↔ f a = b from fun _ => eq_comm,
      ← sum_filter,sum_const,nsmul_eq_mul,multiplicity]
  have off (b : β) (hb : b ∉ B) : p b = 0 := by
    have hn (a : α) : f a ≠ b := fun h => hb (mem_image.mpr ⟨a,mem_univ _,h⟩)
    simp [value,multiplicity,hn]
  have total : (∑ b ∈ B,(p b).toReal) = 1 := by
    have ht : ∑' b, p b = ∑ b ∈ B,p b := tsum_eq_sum off
    rw [← ENNReal.toReal_sum (fun b _ => p.apply_ne_top b), ← ht, p.tsum_coe]
    simp
  change _ ≤ ∑' b, Prefix.summand (p b)
  rw [tsum_eq_sum (s := B) (fun b hb => by simp [off b hb, Prefix.summand])]
  calc
    _ = ∑ b ∈ B, (p b).toReal * (Real.log N - Real.log M) := by rw [← sum_mul,total,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro b _
      change _ ≤ (p b).toReal * (-Real.log (p b).toReal)
      by_cases hz : (p b).toReal = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      have hb : (p b).toReal ≤ (M:ℝ)/N := by
        rw [value, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound b)) (inv_nonneg.mpr hN.le)
      have hlog := Real.log_le_log (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)) hb
      rw [Real.log_div hM'.ne' hN.ne'] at hlog
      linarith

/-- A coarse dyadic cell has exactly 2^h possible finer cell indices. -/
theorem multiplicity_le_of_mesh_gap {α : Type*} [Fintype α] (x : α → ℝ) (l h : ℕ)
    (distinct : ∀ a b, a ≠ b → ((2:ℝ)^(l+h))⁻¹ ≤ |x a-x b|) (z : ℤ) :
    multiplicity (Prefix.cell l ∘ x) z ≤ 2^h := by
  classical
  let S := univ.filter fun a => Prefix.cell l (x a) = z
  let F := Prefix.cell (l+h) ∘ x
  let K : ℤ := 2^h
  have inj := Prefix.cell_injective_of_gap x (l+h) distinct
  have sub : S.image F ⊆ Finset.Ico (K*z) (K*(z+1)) := by
    rintro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hi := (mem_filter.mp ha).2
    change ⌊(2:ℝ)^l*x a⌋ = z at hi
    have lo := Int.floor_le ((2:ℝ)^l*x a)
    have up := Int.lt_floor_add_one ((2:ℝ)^l*x a)
    rw [hi] at lo up
    rw [mem_Ico]
    change K*z ≤ ⌊(2:ℝ)^(l+h)*x a⌋ ∧ ⌊(2:ℝ)^(l+h)*x a⌋ < K*(z+1)
    rw [Int.le_floor, Int.floor_lt, pow_add]
    have hk : (0:ℝ)<2^h := by positivity
    simp only [K,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left lo hk.le]
    · nlinarith only [mul_lt_mul_of_pos_left up hk]
  suffices S.card ≤ 2^h by simpa only [multiplicity,S,Function.comp_apply] using this
  calc
    _ = (S.image F).card := (card_image_of_injective S inj).symm
    _ ≤ (Finset.Ico (K*z) (K*(z+1))).card := card_le_card sub
    _ = _ := by
      simp only [Int.card_Ico,mul_add,mul_one,add_sub_cancel_left,K]
      exact_mod_cast Int.toNat_natCast (2^h)

/-- One fixed number of extra dyadic levels compensates the stopping overshoot. -/
theorem natural_mesh {diam T c : ℝ} (hd : 0 < diam) (hT : 0 < T) (hc : 0 < c) :
    ∃ h : ℕ, ∀ᶠ l : ℕ in atTop, ((2:ℝ)^(l+h))⁻¹ ≤ c * Real.exp (-T)^Prefix.depth diam T l := by
  let b := Real.exp (-T)
  have hb : 0 < b := Real.exp_pos _
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (diam/(c*b)) (by norm_num : (1:ℝ)<2)
  have H := (div_lt_iff₀ (mul_pos hc hb)).mp hh
  refine ⟨h,?_⟩
  filter_upwards [(Prefix.depth_atTop (diam := diam) hT).eventually (eventually_gt_atTop 0)] with l hl
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have prev : ((2:ℝ)^l)⁻¹ < diam*b^j := lt_of_not_ge fun hp =>
    (by omega : ¬Prefix.depth diam T l ≤ j) ((Prefix.depth_le_iff hd hT l j).mpr hp)
  rw [hj,pow_succ,pow_add,mul_inv_rev,← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^h)).mpr
  have more := mul_le_mul_of_nonneg_right H.le (pow_nonneg hb.le j)
  change (2^l : ℝ)⁻¹ ≤ c*(b^j*b)*2^h
  linarith only [prev,by simpa only [mul_assoc,mul_left_comm,mul_comm] using more]

theorem wordLaw_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    Prefix.wordLaw (fun i => PMF.uniformOfFintype (A i)) = PMF.uniformOfFintype _ := by
  ext a
  simp [Prefix.wordLaw_apply,PMF.uniformOfFintype_apply,Fintype.card_pi]
  exact (ENNReal.prod_inv_distrib (s := univ) (f := fun i => (Fintype.card (A i) : ℝ≥0∞))
    (fun _ _ _ _ _ => Or.inr (by finiteness))).symm

/-- A deterministic coarse error at the paper's stopping depth for uniform words.
The nontrivial hypothesis is separation at the actual contraction scale. -/
theorem natural_coarse_loss {A : ℕ → Type*} [∀ j,Fintype (A j)] [∀ j,Nonempty (A j)]
    {diam T c : ℝ} (hd : 0 < diam) (hT : 0 < T) (hc : 0 < c)
    (digit : (j : ℕ) → A j → ℝ)
    (gap : ∀ m, ∀ u v, u ≠ v → c*Real.exp (-T)^m ≤
      |Prefix.prefixValue (Real.exp (-T)) digit m u - Prefix.prefixValue (Real.exp (-T)) digit m v|) :
    ∃ K ≥ (0:ℝ), ∀ᶠ l : ℕ in atTop,
      |Prefix.fineBits diam T 0 digit (fun j => PMF.uniformOfFintype (A j)) l -
       (∑ j ∈ range (Prefix.depth diam T l), Prefix.nats (PMF.uniformOfFintype (A j)))/Real.log 2| ≤ K := by
  classical
  obtain ⟨h,hh⟩ := natural_mesh hd hT hc
  let M : ℕ := 2^h
  have hM : 0 < M := by positivity
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨Real.log M/Real.log 2,div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) hlog.le,?_⟩
  filter_upwards [hh] with l hres
  let m := Prefix.depth diam T l
  let X := Prefix.prefixValue (Real.exp (-T)) digit m
  let law := fun j => PMF.uniformOfFintype (A j)
  have inj := fun u v huv => hres.trans (gap m u v huv)
  have lower := uniform_loss (Prefix.cell l ∘ X) M hM (multiplicity_le_of_mesh_gap X l h inj)
  have upper := Prefix.coarse_le_word_entropy (Real.exp (-T)) digit law m l
  have total : (∑ j ∈ range m, Prefix.nats (law j)) = Real.log (Fintype.card ((j : Fin m) → A j)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => Prefix.nats (law j)) m,← Prefix.nats_wordLaw]
    simp only [law,wordLaw_uniform,Prefix.nats_uniform,Fintype.card_pi]
  have units : Prefix.dyadicBits (Prefix.prefixLaw (Real.exp (-T)) digit law m).toMeasure l =
      Prefix.nats ((PMF.uniformOfFintype ((j : Fin m) → A j)).map (Prefix.cell l ∘ X))/Real.log 2 := by
    rw [Prefix.dyadicBits_eq_cellLaw,Prefix.prefixLaw,PMF.map_comp]
    simp only [law,wordLaw_uniform,X]
  simp only [Prefix.fineBits,zero_add,one_mul]
  change |Prefix.dyadicBits (Prefix.prefixLaw _ digit law m).toMeasure l - _| ≤ _
  apply abs_le.mpr
  constructor
  · rw [units,total,← sub_div,← neg_div,div_le_div_iff_of_pos_right hlog]
    linarith
  · linarith [show 0 ≤ Real.log M / Real.log 2 from
      div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) hlog.le]

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.uniform_loss
#print axioms BanajiYu.Signed.multiplicity_le_of_mesh_gap
#print axioms BanajiYu.Signed.natural_coarse_loss

