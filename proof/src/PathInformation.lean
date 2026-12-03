import TailInformation
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! On a fixed rule path independent letters have a uniform information bound.
Hoeffding's inequality and Borel--Cantelli control the merged prefix mass at
every sufficiently late depth, on one full-measure set of letter paths. -/
namespace BanajiYu.TailMass
open Finset MeasureTheory ProbabilityTheory Prefix Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {D : ℕ → Type*} [∀ j,Fintype (D j)] [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)]

omit [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)] in
private lemma product_le_exp_info (b : ℝ) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (w : (j : ℕ) → D j) (k : ℕ) :
    binProduct b d p (fun i : Fin k => w i) ≤ Real.exp (-(∑ j ∈ range k,info b (d j) (p j) (w j))) := by
  classical
  by_cases hz : binProduct b d p (fun i : Fin k => w i) = 0
  · rw [hz]; exact (Real.exp_pos _).le
  have hp : 0 < binProduct b d p (fun i : Fin k => w i) := lt_of_le_of_ne
    (prod_nonneg (fun _ _ => sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))) (Ne.symm hz)
  have hne (i : Fin k) (_ : i ∈ univ) : binMass b (d i) (p i) (bin b (d i (w i))) ≠ 0 := by
    intro h
    exact hz (prod_eq_zero (mem_univ i) h)
  rw [← Real.exp_log hp]
  apply le_of_eq
  congr 1
  rw [binProduct,Real.log_prod hne]
  simp only [info,Finset.sum_neg_distrib,neg_neg]
  exact Fin.sum_univ_eq_sum_range (fun j => Real.log (binMass b (d j) (p j) (bin b (d j (w j))))) k

/-- The conditional digit laws may vary at every position. The mean in this
statement is the actual mean bin entropy of those laws. -/
theorem eventual_bin_product (b : ℝ) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    {B J τ : ℝ} (hB : 0 < B) (bound : ∀ j a, |info b (d j) (p j) a| ≤ B)
    (mean : Tendsto (fun k : ℕ => (∑ j ∈ range k,binEntropy b (d j) (p j))/k) atTop (𝓝 J))
    (ht : τ < J) :
    ∀ᵐ w ∂(digitMeasure p), ∀ᶠ k : ℕ in atTop,
      binProduct b d p (fun i : Fin k => w i) ≤ Real.exp (-τ*k) := by
  let P := digitMeasure p
  let H := fun j => binEntropy b (d j) (p j)
  let X := fun j (w : (i : ℕ) → D i) => -info b (d j) (p j) (w j)
  let Y := fun j (w : (i : ℕ) → D i) => H j-info b (d j) (p j) (w j)
  let δ := (J-τ)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr ht)
  let c : ℝ≥0 := (‖B-(-B)‖₊/2)^2
  have hc : 0 < (c:ℝ) := by
    change 0 < ((‖B-(-B)‖₊/2)^2:ℝ≥0)
    have hne : B-(-B) ≠ 0 := by linarith
    exact sq_pos_of_pos (div_pos (nnnorm_pos.mpr hne) (by norm_num))
  have int (j) : ∫ w, X j w ∂P = -H j := by
    have ev := Measure.infinitePi_map_eval (fun i => (p i).toMeasure) j
    change P.map (fun w => w j) = _ at ev
    change (∫ w, -info b (d j) (p j) (w j) ∂P) = _
    dsimp only [H]
    rw [integral_neg,← mean_info,← ev,integral_map (measurable_pi_apply _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  have subG (j) : HasSubgaussianMGF (Y j) c P := by
    have m : Measurable (X j) := (measurable_of_finite (fun a => -info b (d j) (p j) a)).comp (measurable_pi_apply j)
    have bd : ∀ᵐ w ∂P, X j w ∈ Set.Icc (-B) B := Eventually.of_forall fun w => by
      have h := abs_le.mp (bound j (w j))
      exact ⟨by dsimp [X]; linarith [h.2],by dsimp [X]; linarith [h.1]⟩
    have h := hasSubgaussianMGF_of_mem_Icc m.aemeasurable bd
    rw [int] at h
    convert h using 1
    funext w
    dsimp [Y,X]
    ring
  have ind : iIndepFun Y P := iIndepFun_infinitePi (P := fun j => (p j).toMeasure)
    (X := fun j a => H j-info b (d j) (p j) a) (fun _ => measurable_of_finite _)
  let E := fun (k : ℕ) => {w | δ*k ≤ ∑ j ∈ range k,Y j w}
  let t := -δ^2/(2*(c:ℝ))
  have ht' : t < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hd)) (by positivity)
  have tail (k : ℕ) : P (E k) ≤ ENNReal.ofReal (Real.exp (k*t)) := by
    have he := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun ind (c := c) (n := k)
      (fun j _ => subG j) (mul_nonneg hd.le (Nat.cast_nonneg k))
    change P.real (E k) ≤ _ at he
    rw [← ofReal_measureReal (μ := P) (s := E k)]
    apply ENNReal.ofReal_le_ofReal
    apply he.trans_eq
    congr 1
    by_cases hk : (k:ℝ) = 0
    · simp [hk]
    · dsimp [t]
      field_simp
  have finite : (∑' k, P (E k)) ≠ ∞ := ne_top_of_le_ne_top
    (Real.summable_exp_nat_mul_iff.mpr ht').tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum tail)
  filter_upwards [ae_eventually_notMem finite] with w hw
  have lower := mean.eventually_const_lt (show τ+δ < J by dsimp [δ]; linarith)
  filter_upwards [hw,lower,eventually_gt_atTop (0:ℕ)] with k hdev hm hk
  have kr : 0 < (k:ℝ) := by exact_mod_cast hk
  change ¬ δ*k ≤ ∑ j ∈ range k, (H j-info b (d j) (p j) (w j)) at hdev
  rw [sum_sub_distrib] at hdev
  have hmean : (τ+δ)*k < ∑ j ∈ range k,H j := (lt_div_iff₀ kr).mp hm
  apply (product_le_exp_info b d p w k).trans
  apply Real.exp_le_exp.mpr
  linarith [lt_of_not_ge hdev]

end
end BanajiYu.TailMass

#print axioms BanajiYu.TailMass.eventual_bin_product
