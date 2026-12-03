import ProductCutLaw
import SparseRatioCoupling
import Mathlib.Probability.Independence.InfinitePi

/-! Evaluate the true numerator and denominator on the same sample as
their private prefix. Independence of the two realized coordinates is
preserved by the original product-prefix coupling. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix Thin RealClock Peaks
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

theorem independent_pair (μ : I → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] {i j : I} (ne : i≠j) :
    MeasurePreserving (fun x : I → ℝ => (x i,x j)) (Measure.pi μ) ((μ i).prod (μ j)) := by
  have ind : iIndepFun (fun a (x : I → ℝ) => x a) (Measure.pi μ) := by
    rw [← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (fun _ => measurable_id)
  have mi := measurePreserving_eval μ i
  have mj := measurePreserving_eval μ j
  exact ⟨mi.measurable.prodMk mj.measurable,((ind.indepFun ne).map_prod_eq_prod_map_map mi.aemeasurable mj.aemeasurable).trans
    (by rw [mi.map_eq,mj.map_eq])⟩

variable {k n : ℕ} (C : Fin k → RealClock.Coordinate n) (r : Streams C) (m : Fin k → ℕ)

theorem bad_prefix_mass (G₀ : ∀ i,SwapGeometry (C i).sys n) {i j : Fin k} (ne : i≠j)
    (bad : Set ((b : Fin k) → PrefixAt C m b)) (F G : Finset ℝ)
    (w : ((b : Fin k) → PrefixAt C m b) → ℝ) {a R H J L D err : ℝ} {M : ℝ≥0∞}
    (ha : a≠0) (hR : 0<R) (hH : H≤R/2)
    (approx : ∀ᵐ z ∂(PrefixLaw C m).prod (inputProducts C (shiftedStreams C r m)),z.1∈bad →
      let X := placeAddress C r m z.1 z.2
      X j≠0 ∧ |X j|≤D ∧ |w z.1-a*X i/X j|≤err)
    (hit : ∀ v∈bad,|w v|≤L ∧ ∃ p : ℝ,R≤|p| ∧ (∃ c∈F,|p-c|≤H) ∧ (∃ c∈G,|w v*p-c|≤J))
    (frost : ∀ t : ℝ,conditional (C i).sys (C i).q n (r i)
      {x | |x-t|≤(D/|a|)*(2*(L*H+J)/R+err)}≤M) :
    PrefixLaw C m bad≤(F.card:ℝ≥0∞)*G.card*M := by
  let Q := (PrefixLaw C m).prod (inputProducts C (shiftedStreams C r m))
  let X := fun (z : ((b : Fin k) → PrefixAt C m b) × (Fin k → ℝ)) => placeAddress C r m z.1 z.2
  let μ := fun i => conditional (C i).sys (C i).q n (r i)
  have pair := (independent_pair μ ne).comp (product_prefix_sample C G₀ r m)
  have bound := original_ratio_mass Q (μ i) (μ j) (fun z => X z i) (fun z => X z j) (fun z => w z.1)
    pair (bad ×ˢ Set.univ) F G ha hR hH (approx.mono (fun _ h hb => h hb.1)) (fun z hz => hit z.1 hz.1) frost
  simpa only [Q,Measure.prod_prod,measure_univ,mul_one] using bound

theorem ratio_error {x y u v a l M h : ℝ} (lp : 0<l) (yl : l≤y) (vl : l≤v)
    (bound : |x|≤M) (dx : |u-x|≤h) (dy : |v-y|≤h) :
    |a*u/v-a*x/y|≤|a| *(h/l+M*h/l^2) := by
  have yp := lp.trans_le yl
  have vp := lp.trans_le vl
  have normM : 0≤M := (abs_nonneg _).trans bound
  have hh : 0≤h := (abs_nonneg _).trans dx
  have diff : a*u/v-a*x/y=a*((u-x)/v+x*(y-v)/(v*y)) := by field_simp; ring
  rw [diff,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos vp,abs_of_pos yp,abs_sub_comm y v]
  exact add_le_add (div_le_div₀ hh dx lp vl)
    (div_le_div₀ (mul_nonneg normM hh) (mul_le_mul bound dy (abs_nonneg _) normM)
      (sq_pos_of_pos lp) (by rw [pow_two]; exact mul_le_mul vl yl lp.le vp.le))

end
end BanajiYu.Signed.Coding
#print axioms BanajiYu.Signed.Coding.bad_prefix_mass
#print axioms BanajiYu.Signed.Coding.ratio_error
