import SignedWords
import PrefixEntropy
import Mathlib.Probability.Distributions.Uniform

/-! Conditional word weights starting with the original independent symbol weights.
A representative selects a label, and only that label is used when redrawing. -/
namespace BanajiYu.Signed
open Finset Prefix
open scoped ENNReal BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] (S : System ι) (q : ℕ) {n : ℕ}

instance (R : Rule ι n) : Nonempty (Choice S q R) := ⟨reference S q R⟩

def choiceLaw (R : Rule ι n) : PMF (Choice S q R) := PMF.uniformOfFintype _

theorem nats_choiceLaw (R : Rule ι n) :
    Prefix.nats (choiceLaw S q R) = Real.log (Fintype.card (Choice S q R)) :=
  Prefix.nats_uniform _

def iidWord (p : PMF ι) (n : ℕ) : PMF (Word ι n) := Prefix.wordLaw (fun _ => p)

theorem iidWord_eq_of_type (p : PMF ι) {u v : Word ι n} (ht : kind u = kind v) :
    iidWord p n u = iidWord p n v := by
  have h := ((Multiset.coe_eq_coe.mp ht).map (fun a => p a)).prod_eq
  simpa [iidWord,← List.ofFn_comp',List.prod_ofFn] using h

/-- The two fresh words have independent raw laws, before any label is revealed. -/
def rawRuleLaw (p : PMF ι) (n : ℕ) : PMF (Rule ι n) :=
  (iidWord p 2).bind (fun thin => (iidWord p n).map (fun thick => ⟨thin,thick⟩))

def redraw (thin : Word ι 2) (ref : Word ι n) : PMF (Word ι n) :=
  (choiceLaw S q ⟨thin,ref⟩).map (fun w => w.val)

private def fiber (x : Word ι n) : Finset (Word ι n) := by
  classical
  exact univ.filter fun z => label S q z = label S q x

private theorem fiber_card (t : Word ι 2) (x : Word ι n) :
    Fintype.card (Choice S q (⟨t,x⟩ : Rule ι n)) = (fiber S q x).card := by
  classical
  unfold Choice
  exact Fintype.card_subtype _

theorem redraw_apply (t : Word ι 2) (x z : Word ι n) :
    redraw S q t x z = if label S q z = label S q x then ((fiber S q x).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [redraw,PMF.map_apply,tsum_fintype]
  by_cases h : label S q z = label S q x
  · let a : Choice S q (⟨t,x⟩ : Rule ι n) := ⟨z,h⟩
    have he (b : Choice S q (⟨t,x⟩ : Rule ι n)) : z = b.val ↔ a = b := by
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp only [he,h,ite_true,choiceLaw,PMF.uniformOfFintype_apply,fiber_card]
    simp
  · have he (b : Choice S q (⟨t,x⟩ : Rule ι n)) : z ≠ b.val := fun e => h (e ▸ b.2)
    simp [he,h]

/-- Equality of PMFs on raw word identities. Exact affine overlaps of different
words have retained their full probability throughout this identity. -/
theorem redraw_recovers_iidWord (p : PMF ι) (t : Word ι 2) :
    (iidWord p n).bind (redraw S q t) = iidWord p n := by
  classical
  ext z
  rw [PMF.bind_apply,tsum_fintype]
  let F := fiber S q z
  have same {x : Word ι n} (h : label S q z = label S q x) :
      fiber S q x = F := by unfold F fiber; simp only [h]
  have term (x : Word ι n) :
      iidWord p n x * redraw S q t x z =
      if x ∈ F then iidWord p n z * (F.card : ℝ≥0∞)⁻¹ else 0 := by
    rw [redraw_apply]
    by_cases h : label S q z = label S q x
    · have hx : x ∈ F := by simp [F,fiber,h]
      rw [ite_eq_left h,ite_eq_left hx,same h,← iidWord_eq_of_type p (congrArg Label.counts h)]
    · have hx : x ∉ F := by simpa [F,fiber,eq_comm] using h
      simp [h,hx]
  simp_rw [term]
  rw [← Finset.sum_filter]
  have hf : univ.filter (· ∈ F) = F := by ext; simp
  rw [hf, sum_const, nsmul_eq_mul]
  have hmem : z ∈ F := by simp [F,fiber]
  have hpos : (F.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨z,hmem⟩).ne'
  rw [mul_left_comm, ENNReal.mul_inv_cancel hpos (by finiteness), mul_one]

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.nats_choiceLaw
#print axioms BanajiYu.Signed.iidWord_eq_of_type
#print axioms BanajiYu.Signed.redraw_recovers_iidWord

