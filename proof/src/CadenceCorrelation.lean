import CadenceDilation
import RealTypical

/-! The covariance at two physical times depends on their difference.
The real original signed clock provides the required measurable semigroup. -/
namespace BanajiYu.Signed.Cadence
open Set MeasureTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X]

structure Flow (P : Measure X) where
  act : ℝ → X → X
  joint : Measurable (Function.uncurry act)
  zero : ∀ x,act 0 x=x
  pres : ∀ t,0 ≤ t → MeasurePreserving (act t) P P
  add : ∀ s t,0 ≤ s → 0 ≤ t → ∀ x,act (s+t) x=act t (act s x)

variable {P : Measure X} [IsProbabilityMeasure P] (F : Flow P)
def covariance (f : X → ℝ) (t : ℝ) := ∫ x,f x*f (F.act t x) ∂P

omit [IsProbabilityMeasure P] in
theorem act_measurable (t : ℝ) : Measurable (F.act t) := F.joint.comp measurable_prodMk_left

theorem covariance_measurable {f : X → ℝ} (mf : Measurable f) : Measurable (covariance F f) :=
  (((mf.comp measurable_snd).mul (mf.comp F.joint)).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

theorem pair_integrable {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) (s t : ℝ) :
    Integrable (fun x => f (F.act s x)*f (F.act t x)) P := by
  apply Integrable.of_bound ((mf.comp (act_measurable F s)).mul (mf.comp (act_measurable F t))).aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun x => ?_
  change |f (F.act s x)*f (F.act t x)| ≤ 1
  rw [abs_mul]
  exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem covariance_bound {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1) (t : ℝ) : |covariance F f t| ≤ 1 := by
  let h := fun x => f x*f (F.act t x)
  have mh : Measurable h := mf.mul (mf.comp (act_measurable F t))
  have small (x : X) : |h x| ≤ 1 := by
    rw [show h x=f x*f (F.act t x) from rfl,abs_mul]
    exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have int : Integrable h P := Integrable.of_bound mh.aestronglyMeasurable 1 (Filter.Eventually.of_forall small)
  calc
    _ ≤ ∫ x,|h x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _x : X,(1:ℝ) ∂P := integral_mono int.abs (integrable_const _) small
    _ = _ := by simp

omit [IsProbabilityMeasure P] in
theorem two_time {f : X → ℝ} (mf : Measurable f) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ x,f (F.act s x)*f (F.act t x) ∂P) = covariance F f (t-s) := by
  let h := fun x => f x*f (F.act (t-s) x)
  have mh : Measurable h := mf.mul (mf.comp (act_measurable F _))
  have eqn (x) : F.act (t-s) (F.act s x)=F.act t x := by
    rw [← F.add s (t-s) hs (sub_nonneg.mpr ht),add_sub_cancel]
  have same : (∫ x,h (F.act s x) ∂P)=∫ x,h x ∂P := by
    rw [← integral_map (F.pres s hs).aemeasurable mh.aestronglyMeasurable,(F.pres s hs).map_eq]
  simpa only [h,eqn,covariance] using same

end
end BanajiYu.Signed.Cadence

namespace BanajiYu.Signed.RealClock
open MeasureTheory
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n) (p : Weights C)

def physicalFlow : Cadence.Flow (stationaryPaths C p) where
  act t := step C (max t 0) (le_max_right ..)
  joint := Measurable.of_eval fun i => measurable_advance_param (C i).sys ((measurable_pi_apply i).comp measurable_snd)
    (measurable_fst.max measurable_const) (fun _ => le_max_right ..)
  zero w := by
    funext i
    simp only [step,max_self]
    exact advance_zero (w i)
  pres t _ := original_paths_stationary C p _ _
  add s t hs ht w := by
    funext i
    simp only [step,max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht)]
    exact advance_add _ _ _ hs ht

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.Cadence.two_time
#print axioms BanajiYu.Signed.RealClock.physicalFlow
