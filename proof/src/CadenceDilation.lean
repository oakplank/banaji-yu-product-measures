import PalmBalance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Average a bounded covariance over the physical cadence from one to two.
Neighboring integer multiples have interval averages differing by O(1/k). -/
namespace BanajiYu.Signed.Cadence
open Set MeasureTheory
open scoped Interval
noncomputable section

def average (f : ℝ → ℝ) (a : ℝ) := ∫ t in (1:ℝ)..2,f (a*t)

theorem bounded_interval {f : ℝ → ℝ} {M : ℝ} (mf : Measurable f) (hf : ∀ u,|f u| ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  let inst : IsFiniteMeasure (volume.restrict (uIoc a b)) := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_ne_top)
  rw [intervalIntegrable_iff]
  apply Integrable.of_bound mf.aestronglyMeasurable M
  exact Filter.Eventually.of_forall hf

theorem interval_bound {f : ℝ → ℝ} {M : ℝ} (hf : ∀ u,|f u| ≤ M) (a b : ℝ) :
    |∫ u in a..b,f u| ≤ M*|b-a| := by
  simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := f) (C := M) (fun x _ => hf x))

theorem average_bound {f : ℝ → ℝ} {M : ℝ} (hf : ∀ u,|f u| ≤ M) (a : ℝ) : |average f a| ≤ M := by
  simpa only [average,show (2:ℝ)-1=1 from by norm_num,abs_one,mul_one] using
    interval_bound (fun t => hf (a*t)) 1 2

theorem neighboring_averages {f : ℝ → ℝ} {M : ℝ} (mf : Measurable f) (hf : ∀ u,|f u| ≤ M)
    {a : ℝ} (ha : 0<a) : |average f (a+1)-average f a| ≤ 4*M/(a+1) := by
  let A := fun b : ℝ => ∫ u in b..b*2,f u
  have scale {b : ℝ} (hb : b ≠ 0) : b*average f b=A b := by
    rw [average,intervalIntegral.integral_comp_mul_left f hb,mul_one,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hb,one_mul]
  have add (b c d : ℝ) := intervalIntegral.integral_add_adjacent_intervals (bounded_interval mf hf b c) (bounded_interval mf hf c d)
  have h1 := add a (a+1) ((a+1)*2)
  have h2 := add a (a*2) ((a+1)*2)
  have e : A (a+1)-A a = (∫ u in a*2..(a+1)*2,f u)-(∫ u in a..a+1,f u) := by
    dsimp only [A]
    linarith
  have hfirst := interval_bound hf (a*2) ((a+1)*2)
  have hlast := interval_bound hf a (a+1)
  rw [show (a+1)*2-a*2=2 by ring,abs_of_pos (by norm_num : (0:ℝ)<2)] at hfirst
  rw [show a+1-a=1 by ring,abs_one,mul_one] at hlast
  have dA : |A (a+1)-A a| ≤ 3*M := by
    rw [e]
    exact (abs_sub ..).trans (by linarith)
  have bpos : 0<a+1 := by linarith
  have iden : (average f (a+1)-average f a)*(a+1) = (A (a+1)-A a)-average f a := by
    rw [← scale bpos.ne',← scale ha.ne']
    ring
  apply (le_div_iff₀ bpos).mpr
  calc
    _ = |(average f (a+1)-average f a)*(a+1)| := by rw [abs_mul,abs_of_pos bpos]
    _ ≤ _ := by rw [iden]; exact (abs_sub ..).trans (by linarith [average_bound hf a])

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.neighboring_averages
