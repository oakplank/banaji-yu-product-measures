import TailMass
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The probability discarded by the coarse-bin restriction of the infinite
scalar series. The rule path is fixed, and its digit laws may differ. -/
namespace BanajiYu.TailMass
open Finset MeasureTheory ProbabilityTheory BanajiYu.Prefix
open scoped ENNReal BigOperators
noncomputable section

variable {A : Type*} [Fintype A]

def info (b : ℝ) (d : A → ℝ) (p : PMF A) (a : A) :=
  -Real.log (binMass b d p (bin b (d a)))

def binEntropy (b : ℝ) (d : A → ℝ) (p : PMF A) : ℝ :=
  ∑ i ∈ univ.image (fun a => bin b (d a)), Real.negMulLog (binMass b d p i)

theorem mean_info [MeasurableSpace A] [MeasurableSingletonClass A]
    (b : ℝ) (d : A → ℝ) (p : PMF A) :
    ∫ a, info b d p a ∂p.toMeasure = binEntropy b d p := by
  classical
  rw [p.integral_eq_sum]
  let f := fun a => bin b (d a)
  have into (a : A) (ha : a ∈ univ) : f a ∈ univ.image f := mem_image_of_mem _ ha
  rw [← sum_fiberwise_of_maps_to into (fun a => (p a).toReal • info b d p a)]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ a ∈ univ.filter (fun a => f a = i), (p a).toReal * (-Real.log (binMass b d p i)) := by
      apply sum_congr rfl
      intro a ha
      simp only [info, show bin b (d a) = i from (mem_filter.mp ha).2,smul_eq_mul]
    _ = _ := by rw [← sum_mul]; simp [f,binMass,Real.negMulLog_def]

lemma info_nonneg (b : ℝ) (d : A → ℝ) (p : PMF A) (a : A) : 0 ≤ info b d p a := by
  have total : (∑ c, (p c).toReal) = 1 := by
    have hs : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i),hs, ENNReal.toReal_one]
  have hle : binMass b d p (bin b (d a)) ≤ 1 := by
    rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => ENNReal.toReal_nonneg)
  exact neg_nonneg.mpr (Real.log_nonpos (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hle)

variable {D : ℕ → Type*} [∀ j, Fintype (D j)] [∀ j, MeasurableSpace (D j)]
  [∀ j, MeasurableSingletonClass (D j)]

/-- Chebyshev's inequality for the discarded code words. The center of the
estimate uses the actual Shannon entropies of the scalar block bins. -/
theorem product_exception (b : ℝ) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    {B c : ℝ} (bound : ∀ j a, info b (d j) (p j) a ≤ B) (hc : 0 < c) (k : ℕ) :
    (digitMeasure p).real {w |
      Real.exp (c - ∑ j ∈ range k, binEntropy b (d j) (p j)) <
        binProduct b d p (fun i : Fin k => w i)} ≤ k*(B/2)^2/c^2 := by
  classical
  let P := digitMeasure p
  let X := fun j (w : (j : ℕ) → D j) => info b (d j) (p j) (w j)
  let Y := ∑ j ∈ range k, X j
  have m (j : ℕ) : Measurable (X j) :=
    (measurable_of_finite (info b (d j) (p j))).comp (measurable_pi_apply j)
  have hbnd (j : ℕ) : ∀ᵐ w ∂P, X j w ∈ Set.Icc 0 B :=
    Filter.Eventually.of_forall fun w => ⟨info_nonneg ..,bound j _⟩
  have lp (j : ℕ) : MemLp (X j) 2 P :=
    memLp_of_bounded (hbnd j) (m j).aestronglyMeasurable 2
  have lpY : MemLp Y 2 P := memLp_finsetSum' _ (fun j _ => lp j)
  have iind : iIndepFun X P := iIndepFun_infinitePi (P := fun j => (p j).toMeasure)
    (X := fun j => info b (d j) (p j)) (fun _ => measurable_of_finite _)
  have var : variance Y P ≤ k*(B/2)^2 := by
    rw [show Y = ∑ j ∈ range k, X j from rfl, IndepFun.variance_sum
      (fun j _ => lp j) (fun _ _ _ _ h => iind.indepFun h)]
    calc
      _ ≤ ∑ _j ∈ range k, (B/2)^2 := sum_le_sum (fun j _ => by
        simpa only [sub_zero] using variance_le_sq_of_bounded (hbnd j) (m j).aemeasurable)
      _ = _ := by simp
  have int (j : ℕ) : ∫ w, X j w ∂P = binEntropy b (d j) (p j) := by
    have ev := Measure.infinitePi_map_eval (fun i => (p i).toMeasure) j
    change P.map (fun w => w j) = _ at ev
    rw [← mean_info, ← ev,integral_map (measurable_pi_apply j).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  have hsum : ∫ w, Y w ∂P = ∑ j ∈ range k, binEntropy b (d j) (p j) := by
    simp only [Y,Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => (lp j).integrable (by norm_num))]
    simp_rw [int]
  have sub : {w | Real.exp (c - ∑ j ∈ range k, binEntropy b (d j) (p j)) <
      binProduct b d p (fun i : Fin k => w i)} ⊆ {w | c ≤ |Y w - ∫ u, Y u ∂P|} := by
    intro w hw
    have hpos : 0 < binProduct b d p (fun i : Fin k => w i) :=
      (Real.exp_pos _).trans hw
    have hn (i : Fin k) (_ : i ∈ univ) : binMass b (d i) (p i) (bin b (d i (w i))) ≠ 0 := by
      intro hz
      exact hpos.ne' (prod_eq_zero (mem_univ i) hz)
    have hlog := Real.log_lt_log (Real.exp_pos _) hw
    rw [Real.log_exp,binProduct,Real.log_prod hn] at hlog
    have negY : -Y w = ∑ i : Fin k, Real.log (binMass b (d i) (p i) (bin b (d i (w i)))) := by
      simp only [Y,Finset.sum_apply,X,info,Finset.sum_neg_distrib,neg_neg]
      exact (Fin.sum_univ_eq_sum_range (fun i => Real.log (binMass b (d i) (p i) (bin b (d i (w i))))) k).symm
    change c ≤ |Y w - ∫ u, Y u ∂P|
    rw [hsum]
    rw [← negY] at hlog
    exact (by linarith : c ≤ -(Y w-∑ j ∈ range k, binEntropy b (d j) (p j))).trans (neg_le_abs _)
  have he := (measure_mono (μ := P) sub).trans (meas_ge_le_variance_div_sq lpY hc)
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))).trans
    (div_le_div_of_nonneg_right var (sq_nonneg _))

/-- One measurable restriction works for all centers of the actual infinite
series. The cardinality of each digit alphabet may depend on its position. -/
theorem smooth_series {b M B c : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M)
    (K : ℕ) (hK : M/(1-b)+1 ≤ K)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (hd : ∀ j a, |d j a| ≤ M) (hi : ∀ j a, info b (d j) (p j) a ≤ B)
    (hc : 0 < c) (k : ℕ) :
    ∃ G : Set ((j : ℕ) → D j), MeasurableSet G ∧
      (digitMeasure p).real Gᶜ ≤ k*(B/2)^2/c^2 ∧
      ∀ y : ℝ, (digitMeasure p).real {w | |(∑' j : ℕ, b^j*d j (w j))-y| ≤ b^k ∧ w ∈ G} ≤
        Real.exp (c-∑ j ∈ range k, binEntropy b (d j) (p j))*(2*(K:ℝ)+1)^k := by
  let v := Real.exp (c-∑ j ∈ range k, binEntropy b (d j) (p j))
  let W := fun (w : (j : ℕ) → D j) (i : Fin k) => w i
  let G := {w | binProduct b d p (W w) ≤ v}
  have m : Measurable W := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  refine ⟨G,measurableSet_le ((measurable_of_finite (binProduct b d p (k := k))).comp m)
    measurable_const,?_,fun y => restricted_series hb hlt hM K hK d p hd k y v (Real.exp_pos _).le⟩
  have he : Gᶜ = {w | v < binProduct b d p (W w)} := by ext; simp [G]
  rw [he]
  exact product_exception b d p hi hc k

end
end BanajiYu.TailMass

#print axioms BanajiYu.TailMass.product_exception
#print axioms BanajiYu.TailMass.smooth_series
