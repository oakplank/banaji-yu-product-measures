import RealFreshBox

/-! Every zero-probability statement about full raw histories under the
stationary product also holds for the original independent fresh histories. -/
namespace BanajiYu.Signed.RealClock
open Set Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n) (p : Weights C)

abbrev Streams := (i : Fin k) → ℕ → Rule (Fin (C i).size) n
def pathStreams (w : Paths C) : Streams C := fun i => (w i).rule
def freshStreams : Measure (Streams C) := Measure.pi (fun i => digitMeasure (fun _ : ℕ => rawRuleLaw (p i) n))
instance : IsProbabilityMeasure (freshStreams C p) := by unfold freshStreams; infer_instance

theorem measurable_pathStreams : Measurable (pathStreams C) :=
  Measurable.of_eval fun i => (measurable_stream (C i).sys).comp (measurable_pi_apply i)

def initialSlice := (Set.univ : Set (Fin k)).pi (fun i => entranceSlice (C i).sys (rawRuleLaw (p i) n))
def initialMass := ∏ i,entranceMass (C i).sys (rawRuleLaw (p i) n)

theorem original_full_stream_law : ((stationaryPaths C p).restrict (initialSlice C p)).map (pathStreams C)=
    initialMass C p • freshStreams C p := by
  let q := fun i => rawRuleLaw (p i) n
  let σ := fun i => stationaryCoordinate (C i).sys (q i)
  let E := fun i => entranceSlice (C i).sys (q i)
  let r := fun i => stream (C i).sys (n := n)
  let μ := fun i => ((σ i).restrict (E i)).map (r i)
  have mr (i) : Measurable (r i) := measurable_stream (C i).sys
  change ((Measure.pi σ).restrict (Set.univ.pi E)).map (fun w i => r i (w i))=_
  rw [Measure.restrict_pi_pi,Measure.pi_map_pi (fun i => (mr i).aemeasurable)]
  change Measure.pi μ=_
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,freshStreams,Measure.pi_pi,initialMass]
  simp only [μ,σ,E,r,q,original_fresh_box,Measure.smul_apply,smul_eq_mul,prod_mul_distrib]

theorem fresh_streams_ac : freshStreams C p ≪ (stationaryPaths C p).map (pathStreams C) := by
  have ne : initialMass C p ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => entranceMass_ne (C i).sys (rawRuleLaw (p i) n))
  apply Measure.AbsolutelyContinuous.mk
  intro E mE zero
  have small : (stationaryPaths C p).restrict (initialSlice C p) ((pathStreams C) ⁻¹' E)=0 := by
    rw [Measure.map_apply (measurable_pathStreams C) mE] at zero
    exact le_antisymm ((Measure.restrict_le_self (s := initialSlice C p) ((pathStreams C) ⁻¹' E)).trans_eq zero) bot_le
  rw [← Measure.map_apply (measurable_pathStreams C) mE,original_full_stream_law,Measure.smul_apply,smul_eq_mul] at small
  exact (mul_eq_zero.mp small).resolve_left ne

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_full_stream_law
#print axioms BanajiYu.Signed.RealClock.fresh_streams_ac
