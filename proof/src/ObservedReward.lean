import StationaryReward
import ErasedAlphabet

/-! The stationary mean for the actual iid tags can be evaluated on complete
physical payloads. If each payload earns its tick rewards, the retention
probability is the exact loss factor. -/
namespace BanajiYu.Signed.Tick.Reward
open Finset MeasureTheory ProbabilityTheory Trace Markov Mark Stage Extraction Prefix
open scoped ENNReal BigOperators
noncomputable section

theorem observed_mean {S Y : Type*} [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (B : S → Measure (Y × S)) [∀ s,IsProbabilityMeasure (B s)] (f : Y → ℝ) :
    (∑ y,(observed ρ B y).toReal*f y) = ∫ s,(∫ p,f p.1 ∂B s) ∂ρ := by
  let inst := bind_probability ρ B
  have m := (Measure.isProbabilityMeasure_map_iff (measurable_fst (α := Y) (β := S)).aemeasurable).mpr inst
  calc
    _ = ∫ y,f y ∂(observed ρ B).toMeasure := ((observed ρ B).integral_eq_sum f).symm
    _ = _ := by
      change (∫ y,f y ∂((ρ.bind B).map Prod.fst).toPMF.toMeasure) = _
      rw [Measure.toPMF_toMeasure,integral_map measurable_fst.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
      exact finite_bind_mean ρ B (fun t => f t.1)

variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]

theorem label_entropy (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)
    (H : ∀ i,R i → ℝ) (hq : ∀ i r,0<Q i r) (p : ℕ) (hub : GSlot L) (m : ℕ)
    {A : GHistory L (m*p) → Type*} [∀ h,Fintype (A h)] (P : ∀ h,PMF (A h))
    (entropy : ∀ h,nats (P h) = rewardSum L H h) (a : ℝ≥0∞) (ha : a ≤ 1) :
    let ρ := (classPMF (groupStep Q L flip p) hub (groupWeights Q L) (positive_weights Q L hp hq)).toMeasure
    let B := law Q L hp flip p hub (m*p) (entire Q L flip p hub)
    let π := observed ρ B
    (∑ z : Option (GHistory L (m*p)),(tagLaw π a ha z).toReal*nats (letterLaw P z)) =
      a.toReal*(((m*p:ℕ):ℝ)*groupRate Q L H) := by
  let C0 := C Q L flip p hub
  let ρ := (classPMF (groupStep Q L flip p) hub (groupWeights Q L) (positive_weights Q L hp hq)).toMeasure
  let tag := entire (n := m*p) Q L flip p hub
  let B := law Q L hp flip p hub (m*p) tag
  let π := observed ρ B
  change (∑ z,(tagLaw π a ha z).toReal*nats (letterLaw P z)) = _
  rw [entropy_erase,show π = observed ρ B from rfl]
  simp_rw [entropy]
  rw [observed_mean ρ B]
  have one (s : C0) : (∫ y,rewardSum L H y.1 ∂B s) = ∫ h,rewardSum L H h ∂groupHistoryLaw Q L hp flip (m*p) s.val := by
    change (∫ y,rewardSum L H y.1 ∂(groupHistoryLaw Q L hp flip (m*p) s.val).map tag) = _
    exact integral_map (measurable_of_finite tag).aemeasurable (measurable_of_finite _).aestronglyMeasurable
  simp_rw [one]
  exact congrArg (a.toReal * ·) (stationary_payload_reward Q L hp flip H hq p hub m)

end
end BanajiYu.Signed.Tick.Reward

#print axioms BanajiYu.Signed.Tick.Reward.observed_mean
#print axioms BanajiYu.Signed.Tick.Reward.label_entropy
