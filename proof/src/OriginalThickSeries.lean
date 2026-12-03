import OriginalInputSplit

/-! The original affine input is the sum of a fixed translation, its
random thick shifts and its independent signed binary swaps. -/
namespace BanajiYu.Signed.Coding
open Set Finset MeasureTheory ProbabilityTheory Prefix Thin
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) (q n : ℕ)

def rawThick (r : ℕ → Rule ι n) (Z : ℕ → Table S q n) :=
  ∑' j,discount (fun a => slope S (r a)) j*thickOffset (S := S) (r j) (Z j (r j)).val

def fixedThin (r : ℕ → Rule ι n) :=
  ∑' j,discount (fun a => slope S (r a)) j*(wordMap S (r j).thin).shift

theorem summable_weighted (G : SwapGeometry S n) (r : ℕ → Rule ι n)
    (f : Rule ι n → Word ι n → ℝ) (u : ℕ → Word ι n) :
    Summable (fun j => discount (fun a => slope S (r a)) j*f (r j) (u j)) := by
  classical
  let M := ∑ R : Rule ι n,∑ w : Word ι n,|f R w|
  apply ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) < 1)).summable.mul_right M).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs,abs_mul]
  have h : |f (r j) (u j)| ≤ M := (single_le_sum (fun a _ => abs_nonneg (f (r j) a)) (mem_univ (u j))).trans
    (single_le_sum (fun a _ => sum_nonneg (fun b _ => abs_nonneg (f a b))) (mem_univ (r j)))
  exact mul_le_mul (discount_le (fun a => G.quarter (r a)) j) h (abs_nonneg _) (by positivity)

theorem input_components (G : SwapGeometry S n) (r : ℕ → Rule ι n) (u : ℕ → Bool) (Z : ℕ → Table S q n) :
    input S q n r (u,Z)=fixedThin S n r+rawThick S q n r Z+binary (amplitudes S r) u := by
  rw [input_split S q n G]
  congr 1
  let a := fun j => slope S (r j)
  let v := fun j => (Z j (r j)).val
  let o := fun _ : ℕ => false
  let w := realizedWords S q n (r,(o,Z))
  let P := pairedSystem S n
  have eqn : (fun j => (P.map (w j)).scale)=a := funext (fun j => drawn_scale S q n (r j) false (Z j))
  have h1 := summable_weighted S n G r (fun R _ => (wordMap S R.thin).shift) v
  have h2 := summable_weighted S n G r (fun R z => thickOffset (S := S) R z) v
  change (∑' j,discount (fun t => (P.map (w t)).scale) j*(P.map (w j)).shift)=_
  rw [eqn,fixedThin,rawThick,← h1.tsum_add h2]
  apply tsum_congr
  intro j
  change discount a j*((wordMap S (r j).thin).shift+(wordMap S (r j).thin).scale*(wordMap S (v j)).shift)=
    discount a j*(wordMap S (r j).thin).shift+discount a j*((wordMap S (r j).thin).scale*(wordMap S (v j)).shift)
  ring
end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.summable_weighted
#print axioms BanajiYu.Signed.Coding.input_components
