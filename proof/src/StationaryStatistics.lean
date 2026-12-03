import StationaryComponents
import UpperComponents

/-! Measurability and integration of observed scalar entropy and its
ordinary dyadic components for a family indexed by continuous phases. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Ω → Measure ℝ)
def MeasurableLaw := ∀ E : Set ℝ,MeasurableSet E → Measurable fun w => ν w E

theorem table_meas (mn : MeasurableLaw ν) (H h : ℝ) (I J : Finset ℤ) (i : I) (v : J) :
    Measurable fun w => table (ν w) H h I J i v :=
  (mn _ ((measurableSet_eq_fun ((measurable_id.div_const H).floor) measurable_const).inter
    (measurableSet_eq_fun ((measurable_id.div_const h).floor) measurable_const))).ennreal_toReal

theorem mesh_meas (mn : MeasurableLaw ν) (rad : ℝ) (j : ℕ) :
    Measurable fun w => meshH (ν w) rad j := by
  unfold meshH
  exact univ.measurable_fun_sum fun i _ => Real.continuous_negMulLog.measurable.comp
    (mn _ (measurableSet_eq_fun ((measurable_id.div_const (mesh j)).floor) measurable_const)).ennreal_toReal

theorem loss_meas (mn : MeasurableLaw ν) (rad u : ℝ) (j m : ℕ) :
    Measurable fun w => loss (ν w) rad u j m := by
  let P := fun w => table (ν w) (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  have mp (i v) : Measurable (fun w => P w i v) := table_meas ν mn .. 
  have mr (i) : Measurable (fun w => row (P w) i) := univ.measurable_fun_sum fun v _ => mp i v
  have me (i) : Measurable (fun w => entropy (P w) i) := univ.measurable_fun_sum fun v _ =>
    Real.continuous_negMulLog.measurable.comp ((mp i v).div (mr i))
  exact univ.measurable_fun_sum fun i _ => (mr i).mul (measurable_const.max (measurable_const.sub (me i)))

theorem upper_meas (mn : MeasurableLaw ν) (rad u : ℝ) (j m : ℕ) :
    Measurable fun w => upperMass (ν w) rad u j m := by
  classical
  let P := fun w => table (ν w) (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  have mp (i v) : Measurable (fun w => P w i v) := table_meas ν mn ..
  have mr (i) : Measurable (fun w => row (P w) i) := univ.measurable_fun_sum fun v _ => mp i v
  have me (i) : Measurable (fun w => entropy (P w) i) := univ.measurable_fun_sum fun v _ =>
    Real.continuous_negMulLog.measurable.comp ((mp i v).div (mr i))
  exact univ.measurable_fun_sum fun i _ => (mr i).ite (measurableSet_le measurable_const (me i)) measurable_const

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.mesh_meas
#print axioms BanajiYu.Stationary.loss_meas
#print axioms BanajiYu.Stationary.upper_meas
