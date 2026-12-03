import ClockExtraction
import PathReward

/-! At every sampled time, the original physical endpoints preserve the
conditional stationary law on the reachable class. -/
namespace BanajiYu.Signed.Tick.Stage
open Finset MeasureTheory ProbabilityTheory Trace Markov Extraction
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]
variable (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool) (p : ℕ) (hub : GSlot L)

theorem exact_atom (m : ℕ) (s t : C Q L flip p hub) :
    (law Q L hp flip p hub (m*p) (finish Q L flip p hub) s).real {t} =
    iterate (inside (groupStep Q L flip p) hub) m s t := by
  let K := groupStep Q L flip p
  let C0 := C Q L flip p hub
  let M := law Q L hp flip p hub (m*p) (finish Q L flip p hub) s
  let A := inside K hub
  have nn (x y) : 0 ≤ K x y := prod_nonneg fun i _ => iterate_nonnegative _ (fun _ _ => measureReal_nonneg) _ (x i) (y i)
  have bound (u : C0) : iterate A m s u ≤ M.real {u} :=
    (class_iterate K hub nn m s u).le.trans (buffer_atom _ _ _ _ _ _ m s u)
  have total : (∑ u : C0,M.real {u}) = 1 := by
    have h := finite_mean M (fun _ => 1)
    simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,mul_one] using h.symm
  have z : (∑ u : C0,(M.real {u}-iterate A m s u))=0 := by
    rw [sum_sub_distrib,total,iterate_rows A (class_rows K hub nn (group_rows Q L hp flip p) ) m,sub_self]
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun u _ => sub_nonneg.mpr (bound u))).mp z t (mem_univ _))

theorem end_stationary (hq : ∀ i r,0<Q i r) (m : ℕ) :
    let ρ := (classPMF (groupStep Q L flip p) hub (groupWeights Q L) (positive_weights Q L hp hq)).toMeasure
    ρ.bind (law Q L hp flip p hub (m*p) (finish Q L flip p hub)) = ρ := by
  let K := groupStep Q L flip p
  let C0 := C Q L flip p hub
  let π := classPMF K hub (groupWeights Q L) (positive_weights Q L hp hq)
  let ρ := π.toMeasure
  let M := law Q L hp flip p hub (m*p) (finish Q L flip p hub)
  have inst := Mark.bind_probability ρ M
  have nn (x y) : 0 ≤ K x y := prod_nonneg fun i _ => iterate_nonnegative _ (fun _ _ => measureReal_nonneg) _ (x i) (y i)
  have weight (s : C0) : ρ.real {s} = classWeight K hub (groupWeights Q L) s := by
    rw [Measure.real,show ρ = π.toMeasure from rfl,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),class_pmf_weight]
    exact ENNReal.toReal_ofReal (div_nonneg (positive_weights Q L hp hq _).le (sum_nonneg fun x _ => (positive_weights Q L hp hq x).le))
  change ρ.bind M = ρ
  apply Measure.ext_of_singleton
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (ρ.bind M).real {t} = ρ.real {t}
  rw [bind_real ρ M _ (measurableSet_singleton t),weight]
  simp_rw [weight,show ∀ s, (M s).real {t} = _ from fun s => exact_atom Q L hp flip p hub m s t]
  exact iterate_preserves (inside K hub) _ (class_stationary K hub (groupWeights Q L) (positive_weights Q L hp hq)
    nn (group_rows Q L hp flip p) (group_stationary Q L hp flip p)) m t

end
end BanajiYu.Signed.Tick.Stage

#print axioms BanajiYu.Signed.Tick.Stage.exact_atom
#print axioms BanajiYu.Signed.Tick.Stage.end_stationary
