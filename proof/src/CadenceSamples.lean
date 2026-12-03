import CadencePairs
import CadenceGrid

/-! Uniform bounds on the actual square-grid correlations of signed
discrepancies. The near and far estimates use the same observable. -/
namespace BanajiYu.Signed.Cadence
open Set Finset MeasureTheory
open scoped Interval BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] (F : Flow P)

def sample (f : X → ℝ) (m i : ℕ) (z : ℝ × X) := contrast F f ((m:ℝ)*i) z.1 z.2
def pairMean (f : X → ℝ) (m i j : ℕ) (t : ℝ) := ∫ x,sample F f m i (t,x)*sample F f m j (t,x) ∂P
def pairValue (f : X → ℝ) (m i j : ℕ) := ∫ t in (1:ℝ)..2,pairMean F f m i j t

omit [IsProbabilityMeasure P] in
theorem measurable_sample {f : X → ℝ} (mf : Measurable f) (m i : ℕ) : Measurable (sample F f m i) := by
  have atTime (a : ℝ) : Measurable (fun z : ℝ × X => f (F.act (a*z.1) z.2)) :=
    mf.comp (F.joint.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  exact (atTime _).sub (atTime _)

omit [IsProbabilityMeasure P] in
theorem sample_bound {f : X → ℝ} (hf : ∀ x,|f x| ≤ 1) (m i : ℕ) (z : ℝ × X) : |sample F f m i z| ≤ 2 :=
  (abs_sub ..).trans (by linarith [hf (F.act (((m:ℝ)*i)*z.1) z.2),hf (F.act (((m:ℝ)*i+1)*z.1) z.2)])

theorem measurable_pairMean {f : X → ℝ} (mf : Measurable f) (m i j : ℕ) : Measurable (pairMean F f m i j) :=
  (((measurable_sample F mf m i).mul (measurable_sample F mf m j)).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

omit [IsProbabilityMeasure P] in
theorem sample_product_bound {f : X → ℝ} (hf : ∀ x,|f x| ≤ 1) (m i j : ℕ) (z : ℝ × X) :
    |sample F f m i z*sample F f m j z| ≤ 4 := by
  rw [abs_mul]
  exact (mul_le_mul (sample_bound F hf _ _ _) (sample_bound F hf _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem sample_product_integrable {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) (m i j : ℕ) (t : ℝ) :
    Integrable (fun x => sample F f m i (t,x)*sample F f m j (t,x)) P :=
  Integrable.of_bound (((measurable_sample F mf m i).mul (measurable_sample F mf m j)).comp measurable_prodMk_left).aestronglyMeasurable
    4 (Filter.Eventually.of_forall fun x => sample_product_bound F hf m i j (t,x))

theorem pairMean_bound {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) (m i j : ℕ) (t : ℝ) :
    |pairMean F f m i j t| ≤ 4 := by
  calc
    _ ≤ ∫ x,|sample F f m i (t,x)*sample F f m j (t,x)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _x : X,(4:ℝ) ∂P := integral_mono (sample_product_integrable F mf hf m i j t).abs (integrable_const _)
      (fun x => sample_product_bound F hf m i j (t,x))
    _ = _ := by simp

theorem pairValue_bound {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) (m i j : ℕ) :
    pairValue F f m i j ≤ 4 := by
  apply (le_abs_self _).trans
  simpa only [pairValue,show (2:ℝ)-1=1 from by norm_num,abs_one,mul_one] using
    interval_bound (pairMean_bound F mf hf m i j) 1 2

omit [IsProbabilityMeasure P] in
theorem pairValue_symm (f : X → ℝ) (m i j : ℕ) : pairValue F f m i j=pairValue F f m j i := by
  simp only [pairValue,pairMean,mul_comm (sample F f m i _)]

theorem pairValue_far {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1)
    {m i j K : ℕ} (hm : 0 < m) (hK : 1 < K) (hij : i+K ≤ j) : pairValue F f m i j ≤ 8/(K:ℝ) := by
  let a : ℝ := (m:ℝ)*i
  let d : ℝ := (m:ℝ)*((j-i:ℕ):ℝ)
  have ij : i ≤ j := by omega
  have upper : (m:ℝ)*(j:ℝ) = a+d := by dsimp [a,d]; rw [Nat.cast_sub ij]; ring
  have kd : (K:ℝ) ≤ d := by
    change (K:ℝ) ≤ m*((j-i:ℕ):ℝ)
    exact_mod_cast (show K ≤ m*(j-i) from (by omega : K ≤ j-i).trans (Nat.le_mul_of_pos_left _ hm))
  have kp : (1:ℝ) < K := by exact_mod_cast hK
  have dg := kp.trans_le kd
  have eqn : pairValue F f m i j = correlationDifference (covariance F f) d := by
    change (∫ t in (1:ℝ)..2,∫ x,contrast F f a t x*contrast F f ((m:ℝ)*j) t x ∂P)=_
    rw [upper]
    exact pair_average F mf hf (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) dg.le
  rw [eqn]
  exact ((le_abs_self _).trans (difference_bound (covariance_measurable F mf) (covariance_bound F mf hf) dg)).trans
    (div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans kp) kd)

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.pairValue_far
