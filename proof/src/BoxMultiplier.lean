import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! The actual Fourier multiplier of the difference of two centered
uniform box averages, with bounds at low, middle and high frequencies. -/

open MeasureTheory Set
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def centeredBox (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(2*r)) • volume.restrict (Ioc (-r) r)

theorem centeredBox_probability {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (centeredBox r) := by
  constructor
  simp only [centeredBox,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity),show 1/(2*r)*(r- -r)=1 by field_simp; norm_num]
  exact ENNReal.ofReal_one

theorem charFun_centeredBox {r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (centeredBox r) t=(Real.sinc (r*t):ℂ) := by
  let f (z : ℝ) := Complex.exp ((t:ℂ)*z*Complex.I)
  have transform (z : ℝ) : charFun (Measure.dirac t) z=f z := by
    rw [charFun_apply_real,integral_dirac]; dsimp [f]; ring_nf
  have eq := integral_charFun_Icc (μ := Measure.dirac t) hr
  simp only [transform,integral_dirac,intervalIntegral.integral_of_le (neg_le_self hr.le)] at eq
  rw [charFun_apply_real,centeredBox,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  change (1/(2*r):ℝ) • (∫ z in Ioc (-r) r,f z)=_
  rw [eq,Complex.real_smul]
  push_cast
  have rc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [rc]

def boxMultiplier (x : ℝ) := Real.sinc x-Real.sinc (x/2)

private theorem sinc_minus_one (x : ℝ) : |Real.sinc x-1| ≤ x^2/6 := by
  by_cases hx : x=0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx,show Real.sin x/x-1=(Real.sin x-x)/x by field_simp,
    abs_div,div_le_iff₀ (abs_pos.mpr hx),abs_sub_comm]
  refine (Real.abs_sub_sin_le x).trans_eq ?_
  rw [pow_succ,sq_abs]; ring

theorem boxMultiplier_bounds (x : ℝ) :
    |boxMultiplier x| ≤ x^2 ∧ |boxMultiplier x| ≤ 2 ∧ (x ≠ 0 → |boxMultiplier x| ≤ 3/|x|) := by
  rw [boxMultiplier]
  have lo := abs_sub_le (Real.sinc x) 1 (Real.sinc (x/2))
  rw [abs_sub_comm 1] at lo
  have all := abs_sub_le (Real.sinc x) 0 (Real.sinc (x/2))
  simp only [sub_zero,zero_sub,abs_neg] at all
  refine ⟨lo.trans ?_,all.trans ?_,?_⟩
  · nlinarith [sinc_minus_one x,sinc_minus_one (x/2),sq_nonneg x]
  · linarith [Real.abs_sinc_le_one x,Real.abs_sinc_le_one (x/2)]
  · intro hx
    have bound (y : ℝ) (hy : y ≠ 0) : |Real.sinc y| ≤ 1/|y| := by
      rw [Real.sinc_of_ne_zero hy,abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one y) (abs_nonneg y)
    have half := bound (x/2) (div_ne_zero hx (by norm_num))
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at half
    refine all.trans ((add_le_add (bound x hx) half).trans_eq ?_)
    field_simp; norm_num

theorem charFun_box_difference {r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (centeredBox r) t-charFun (centeredBox (r/2)) t=(boxMultiplier (r*t):ℂ) := by
  rw [charFun_centeredBox hr,charFun_centeredBox (half_pos hr),boxMultiplier,Complex.ofReal_sub]
  rw [show r/2*t=r*t/2 by ring]

#print axioms centeredBox_probability
#print axioms charFun_box_difference
#print axioms boxMultiplier_bounds

end
end BanajiYu.Continue45
