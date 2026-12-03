import CadenceCorrelation

/-! The exact integrated covariance of two separated stride differences on
the stationary phase law. Their common starting index cancels. -/
namespace BanajiYu.Signed.Cadence
open MeasureTheory Set
open scoped Interval
noncomputable section
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] (F : Flow P)

def contrast (f : X → ℝ) (a t : ℝ) (x : X) := f (F.act (a*t) x)-f (F.act ((a+1)*t) x)

theorem contrast_pair {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1)
    {a k t : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    (∫ x,contrast F f a t x*contrast F f (a+k) t x ∂P) =
      2*covariance F f (k*t)-covariance F f ((k+1)*t)-covariance F f ((k-1)*t) := by
  have order (u v : ℝ) (h : u ≤ v) : u*t ≤ v*t := mul_le_mul_of_nonneg_right h ht
  have pair {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
      (∫ x,f (F.act (u*t) x)*f (F.act (v*t) x) ∂P)=covariance F f ((v-u)*t) := by
    rw [two_time F mf (mul_nonneg hu ht) (order u v h),sub_mul]
  have ha1 : 0 ≤ a+1 := by linarith
  let h := fun (v u : ℝ) (x : X) => f (F.act (v*t) x)*f (F.act (u*t) x)
  have inte (v u) : Integrable (h v u) P := pair_integrable F mf hf _ _
  have diff (u) : Integrable (fun x => h a u x-h (a+1) u x) P := (inte a u).sub (inte (a+1) u)
  have term (x) : contrast F f a t x*contrast F f (a+k) t x =
      (h a (a+k) x-h (a+1) (a+k) x)-(h a (a+k+1) x-h (a+1) (a+k+1) x) := by
    dsimp [contrast,h]
    ring
  simp_rw [term]
  rw [integral_sub (diff (a+k)) (diff (a+k+1)),integral_sub (inte ..) (inte ..),integral_sub (inte ..) (inte ..)]
  dsimp only [h]
  rw [pair ha (show a ≤ a+k by linarith),pair ha1 (show a+1 ≤ a+k by linarith),
    pair ha (show a ≤ a+k+1 by linarith),pair ha1 (show a+1 ≤ a+k+1 by linarith),
    show a+k-a=k by ring,show a+k+1-a=k+1 by ring,show a+k-(a+1)=k-1 by ring,
    show a+k+1-(a+1)=k by ring]
  ring

def correlationDifference (c : ℝ → ℝ) (k : ℝ) := 2*average c k-average c (k+1)-average c (k-1)

theorem pair_average {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) {a k : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ k) :
    (∫ t in (1:ℝ)..2, ∫ x,contrast F f a t x*contrast F f (a+k) t x ∂P) =
      correlationDifference (covariance F f) k := by
  let c := covariance F f
  have m := covariance_measurable F mf
  have inte (b : ℝ) : IntervalIntegrable (fun t => c (b*t)) volume 1 2 :=
    bounded_interval (m.comp (measurable_const.mul measurable_id)) (fun t => covariance_bound F mf hf (b*t)) 1 2
  calc
    _ = ∫ t in (1:ℝ)..2, 2*c (k*t)-c ((k+1)*t)-c ((k-1)*t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have lo : (1:ℝ) ≤ t := (Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2) ▸ ht).1
      exact contrast_pair F mf hf ha hk (by linarith)
    _ = _ := by
      rw [intervalIntegral.integral_sub (((inte k).const_mul 2).sub (inte (k+1))) (inte (k-1)),
        intervalIntegral.integral_sub ((inte k).const_mul 2) (inte (k+1)),intervalIntegral.integral_const_mul]
      rfl

theorem difference_bound {c : ℝ → ℝ} (mc : Measurable c) (hc : ∀ u,|c u| ≤ 1) {k : ℝ} (hk : 1 < k) :
    |correlationDifference c k| ≤ 8/k := by
  have h0 : 0 < k := zero_lt_one.trans hk
  have forward := neighboring_averages mc hc h0
  have backward := neighboring_averages mc hc (sub_pos.mpr hk)
  rw [sub_add_cancel] at backward
  have b : 4/(k+1) ≤ 4/k := div_le_div_of_nonneg_left (by norm_num) h0 (by linarith)
  rw [correlationDifference,show 2*average c k-average c (k+1)-average c (k-1) =
    (average c k-average c (k-1))-(average c (k+1)-average c k) by ring]
  apply (abs_sub ..).trans
  norm_num only [mul_one] at forward backward
  linarith [show 4/k+4/k=8/k by ring]

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.pair_average
#print axioms BanajiYu.Signed.Cadence.difference_bound
