import ErgodicBirkhoff
import BernoulliComponents

/-! The entropy observable along an ergodic physical clock need not be iid.
The probability of a low average still tends to zero, uniformly in the
starting time, by Birkhoff and invariance of the actual clock measure. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory FractalGeometry.Ergodic
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω}

theorem lower_windows (erg : Ergodic T P) (f : Ω → ℝ) (mf : Measurable f) (inf : Integrable f P)
    {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop,∀ n : ℕ,P.real {w | (∑ j ∈ range k,f (T^[j+n] w)) < (k:ℝ)*((∫ v,f v ∂P)-δ)} < ε := by
  let J := ∫ v,f v ∂P
  let F := fun k => birkhoffAverage ℝ T f k
  have mF (k : ℕ) : Measurable (F k) := by
    change Measurable (fun w => (k:ℝ)⁻¹ * birkhoffSum T f k w)
    exact measurable_const.mul (measurable_birkhoffSum erg.measurable mf k)
  have conv : TendstoInMeasure P F atTop (fun _ => J) := tendstoInMeasure_of_tendsto_ae
    (fun k => (mF k).aestronglyMeasurable) (birkhoff_ergodic erg inf)
  have ev := (tendstoInMeasure_iff_measureReal_dist.mp conv δ hδ).eventually_lt_const hε
  filter_upwards [ev,eventually_gt_atTop (0:ℕ)] with k small hk
  intro n
  let E := {w | δ ≤ dist (F k w) J}
  have mE : MeasurableSet E := measurableSet_le measurable_const ((mF k).dist measurable_const)
  have eqn : P.real ((T^[n]) ⁻¹' E) = P.real E := congrArg ENNReal.toReal
    ((erg.toMeasurePreserving.iterate n).measure_preimage mE.nullMeasurableSet)
  apply (measureReal_mono (s₂ := (T^[n]) ⁻¹' E) ?_).trans_lt (eqn.trans_lt small)
  intro w hw
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have sum : (∑ j ∈ range k,f (T^[j+n] w)) = birkhoffSum T f k (T^[n] w) := by simp only [birkhoffSum,Function.iterate_add_apply]
  change (∑ j ∈ range k,f (T^[j+n] w)) < (k:ℝ)*(J-δ) at hw
  rw [sum,mul_comm (k:ℝ)] at hw
  change δ ≤ dist (birkhoffAverage ℝ T f k (T^[n] w)) J
  rw [Real.dist_eq,birkhoffAverage,smul_eq_mul,← div_eq_inv_mul]
  have low := (div_lt_iff₀ kr).mpr hw
  exact (show δ ≤ -(birkhoffSum T f k (T^[n] w)/(k:ℝ)-J) by linarith).trans (neg_le_abs _)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.lower_windows
