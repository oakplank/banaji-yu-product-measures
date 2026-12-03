import ClassEndpoint
import ClockReward

/-! The true stationary payload earns exactly its number of unit ticks times
the sum of the individual renewal reward rates. This applies separately
inside each reachable signed class. -/
namespace BanajiYu.Signed.Tick.Reward
open Finset MeasureTheory ProbabilityTheory Trace Markov Mark Stage Extraction
open scoped ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]
variable (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
    (H : ∀ i,R i → ℝ)

def rewardSum {n : ℕ} (h : GHistory L n) := ∑ i,totalReward (earned (L i) (H i)) (h i)
def statePotential (s : GSlot L) := ∑ i,correction (L i) (H i) (rate (Q i) (L i) (H i)) (s i)
def groupRate := ∑ i,rate (Q i) (L i) (H i)

omit [DecidableEq I] [∀ i,DecidableEq (R i)] in
theorem group_balance (n : ℕ) (s : GSlot L) :
    (∫ h,rewardSum L H h + statePotential Q L H (last h) ∂groupHistoryLaw Q L hp flip n s) =
      (n:ℝ)*groupRate Q L H+statePotential Q L H s := by
  let D := fun i => historyLaw (slotStep (Q i) (L i) (hp i) (flip i)) n (s i)
  let inst (i : I) : IsProbabilityMeasure (D i) := history_probability _ (slot_probability _ _ _ _) _ _
  let f := fun i (v : Trace.History (Slot (L i)) n) => totalReward (earned (L i) (H i)) v+
    correction (L i) (H i) (rate (Q i) (L i) (H i)) v.2
  have split (h : GHistory L n) : rewardSum L H h+statePotential Q L H (last h) = ∑ i,f i (h i) :=
    sum_add_distrib.symm
  have ev (i : I) : (∫ h,f i (h i) ∂Measure.pi D) = ∫ v,f i v ∂D i := by
    conv_rhs => rw [← (measurePreserving_eval D i).map_eq]
    exact (integral_map (measurable_pi_apply i).aemeasurable (measurable_of_finite (f i)).aestronglyMeasurable).symm
  change (∫ h,rewardSum L H h+statePotential Q L H (last h) ∂Measure.pi D) = _
  simp_rw [split]
  rw [integral_finsetSum univ (fun i _ => Integrable.of_finite)]
  simp_rw [ev,show ∀ i,(∫ v,f i v ∂D i) = _ from fun i => block_reward (Q i) (L i) (hp i) (flip i) (H i) n (s i),sum_add_distrib,← mul_sum]
  rfl

theorem finish_ae (hq : ∀ i r,0<Q i r) (p : ℕ) (hub : GSlot L) (m : ℕ) (s : C Q L flip p hub) :
    ∀ᵐ h ∂groupHistoryLaw Q L hp flip (m*p) s.val,(finish Q L flip p hub h).val = last h := by
  let ν := groupHistoryLaw Q L hp flip (m*p) s.val
  let P := groupFuture Q
  let v := fun w => groupVisit L hp flip (m*p) (s.val,w)
  have mv : Measurable v := (measurable_group_visit L hp flip _).comp (measurable_const.prodMk measurable_id)
  have pair : MeasurePreserving v P (ν.prod P) := ⟨mv,group_visit_law _ _ _ _ _ _⟩
  have state := (measurePreserving_fst (μ := ν) (ν := P)).comp pair
  change ∀ᵐ h ∂ν,_
  rw [← state.map_eq,ae_map_iff state.measurable.aemeasurable (Set.to_countable _).measurableSet]
  exact Filter.Eventually.of_forall fun w => true_finish Q L hp flip p hub hq m s w

theorem stationary_payload_reward (hq : ∀ i r,0<Q i r) (p : ℕ) (hub : GSlot L) (m : ℕ) :
    let ρ := (classPMF (groupStep Q L flip p) hub (groupWeights Q L) (positive_weights Q L hp hq)).toMeasure
    (∫ s,(∫ h,rewardSum L H h ∂groupHistoryLaw Q L hp flip (m*p) s.val) ∂ρ) =
      ((m*p:ℕ):ℝ)*groupRate Q L H := by
  let C0 := C Q L flip p hub
  let π := classPMF (groupStep Q L flip p) hub (groupWeights Q L) (positive_weights Q L hp hq)
  let ρ := π.toMeasure
  let D := fun s : C0 => groupHistoryLaw Q L hp flip (m*p) s.val
  let V := statePotential Q L H
  let F := rewardSum (n := m*p) L H
  let M := law Q L hp flip p hub (m*p) (finish Q L flip p hub)
  let c := ((m*p:ℕ):ℝ)*groupRate Q L H
  have row (s : C0) : (∫ h,F h ∂D s)+(∫ t,V t.val ∂M s) = c+V s.val := by
    have endeq : (∫ t,V t.val ∂M s) = ∫ h,V (last h) ∂D s := by
      change (∫ t,V t.val ∂(D s).map (finish Q L flip p hub)) = _
      rw [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [finish_ae Q L hp flip hq p hub m s] with h good
      exact congrArg V good
    rw [endeq,← integral_add Integrable.of_finite Integrable.of_finite]
    exact group_balance Q L hp flip H (m*p) s.val
  have stat : ρ.bind M = ρ := end_stationary Q L hp flip p hub hq m
  have balance := congrArg (fun f : C0 → ℝ => ∫ s,f s ∂ρ) (funext row)
  change (∫ s,(∫ h,F h ∂D s)+(∫ t,V t.val ∂M s) ∂ρ) = (∫ s,c+V s.val ∂ρ) at balance
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_add (integrable_const _) Integrable.of_finite,
    integral_const,← finite_bind_mean ρ M,stat] at balance
  change (∫ s,(∫ h,F h ∂D s) ∂ρ) = c
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,add_left_inj] using balance

end
end BanajiYu.Signed.Tick.Reward

#print axioms BanajiYu.Signed.Tick.Reward.group_balance
#print axioms BanajiYu.Signed.Tick.Reward.finish_ae
#print axioms BanajiYu.Signed.Tick.Reward.stationary_payload_reward
