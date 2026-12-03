import RealEntrance
import BernoulliScalarRate

/-! Time occupation biases the current original word by its length. Every
almost-sure rule-stream assertion survives this bias, including both renewal
averages in the scalar theorem. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal BigOperators Topology
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) {n : ℕ}

theorem stationary_rule_ae (q : PMF (Rule ι n)) {good : (ℕ → Rule ι n) → Prop}
    (h : ∀ᵐ r ∂digitMeasure (fun _ : ℕ => q),good r) : ∀ᵐ w ∂stationaryCoordinate S q,good w.rule := by
  have marked : ∀ᵐ x ∂freshBase q,good x.1 := Measure.quasiMeasurePreserving_fst.ae h
  have full : ∀ᵐ z ∂(freshBase q).prod (volume : Measure ℝ),good z.1.1 := Measure.quasiMeasurePreserving_fst.ae marked
  have actual : ∀ᵐ z ∂(stationaryCoordinate S q).map (entrance S),good z.1.1 := by
    rw [original_entrance_law]
    exact Measure.ae_smul_measure (ae_restrict_of_ae full) _
  exact ae_of_ae_map (measurable_entrance S).aemeasurable actual

variable {k : ℕ} (C : Fin k → Coordinate n) (p : Weights C)

theorem stationary_observable (i : Fin k) (f : Rule (Fin (C i).size) n → ℝ) :
    ∀ᵐ w ∂stationaryPaths C p,Tendsto (fun m : ℕ => cumulative (fun r => f ((w i).rule r)) m/m) atTop
      (𝓝 (∫ R,f R ∂originalRule C p i)) := by
  let q := rawRuleLaw (p i) n
  have iid := Components.iid_reward_mean q f
  have eqn : (∫ R,f R ∂originalRule C p i)=∑ R,(q R).toReal*f R := q.integral_eq_sum f
  rw [eqn]
  have row := stationary_rule_ae (C i).sys q iid
  exact (measurePreserving_eval (fun j => stationaryCoordinate (C j).sys (rawRuleLaw (p j) n)) i).quasiMeasurePreserving.ae row

theorem original_stationary_typical : ∀ᵐ w ∂stationaryPaths C p,Typical C p w :=
  (ae_all_iff.mpr fun i => stationary_observable C p i (roof (C i).sys)).and
    (ae_all_iff.mpr fun i => stationary_observable C p i (reward C i))

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.stationary_rule_ae
#print axioms BanajiYu.Signed.RealClock.original_stationary_typical
