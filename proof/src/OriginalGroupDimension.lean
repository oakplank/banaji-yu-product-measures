import ClockDimension
import DimensionLimits

/-! For almost every original reciprocal coefficient vector the full
conditional scalar law of a lattice group has its predicted lower Hausdorff
dimension. Start at any original fresh tuple and integrate its genuine iid
future. Implement the original time normalization in the entropy formula. -/
namespace BanajiYu.Signed.Tick.Payload
open Finset MeasureTheory ProbabilityTheory Prefix Mask Letters Stage Extraction Filter
open scoped ENNReal Topology BigOperators
noncomputable section
local instance {K : Type*} {n : ℕ} : DecidableEq (Rule K n) := Classical.decEq _
variable {k n : ℕ} {g : ℝ} (V : Fin (k+1) → Coordinate n g)

theorem rate_in_physical_time (wgt : Weights V) :
    Reward.groupRate (fun i => rawRuleLaw (wgt i) n) (lengths V) (fiberReward V)/g = Signed.rate V wgt := by
  unfold Reward.groupRate Signed.rate
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  let Q := rawRuleLaw (wgt i) n
  have top : (∫ r,branch V i r ∂Signed.ruleLaw V wgt i) = Reward.mean Q (fiberReward V i) :=
    Q.integral_eq_sum _
  have bot : (∫ r,lengthTime V i r ∂Signed.ruleLaw V wgt i) = Reward.mean Q (fun r => ((lengths V i r):ℝ))*g := by
    rw [show Signed.ruleLaw V wgt i = Q.toMeasure from rfl,Q.integral_eq_sum]
    unfold Reward.mean
    rw [sum_mul]
    exact sum_congr rfl fun r _ => (mul_assoc (Q r).toReal ((lengths V i r):ℝ) g).symm
  rw [top,bot,Reward.rate,div_div]

set_option maxHeartbeats 1800000 in
theorem clock_dimension (Q : (i : Fin (k+1)) → PMF (RuleAt V i)) (hq : ∀ i r,0<Q i r)
    (origin : ∀ i,RuleAt V i) (hg : 0<g) (e : Fin (k+1) → ℝ) (D : ℝ)
    (gap : ∀ P : Paths V,ExponentialGap g D (Signed.digit V P 1 e)) :
    let p := groupStride (lengths V)
    let hub := originState (lengths V) (positive V) origin
    ∀ s : C Q (lengths V) (flips V) p hub,∀ᵐ w ∂groupFuture Q,
      LowerBound (originalScalar V e s.val w) (ENNReal.ofReal (min 1 (Reward.groupRate Q (lengths V) (fiberReward V)/g))) := by
  intro p hub s
  have pp := (group_class_buffer Q hq (lengths V) (positive V) (flips V) origin).1
  apply exhaust_fraction _ _ _ g hg p pp
  intro a ha hlt
  obtain ⟨b,one⟩ := clock_fraction V Q hq origin a ha hlt hg e D gap
  exact ⟨b,fun ℓ hl => one ℓ hl s⟩

set_option maxHeartbeats 1800000 in
theorem original_group_dimension {μ : Fin (k+1) → Measure ℝ} (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ)
    (hg : 0<g) (pos : ∀ i,(μ i).support ⊆ Set.Ioi 0) (dims : ∀ i,0<lowerCorrelationDimension (μ i)) :
    let V := presented A n
    let Q := fun i => rawRuleLaw (symbolLaw (A i)) n
    ∀ᵐ x ∂Measure.pi μ,∀ origin : ∀ i,RuleAt V i,∀ᵐ w ∂groupFuture Q,
      LowerBound (originalScalar V (fun i => (x i)⁻¹) (originState (lengths V) (positive V) origin) w)
        (ENNReal.ofReal (min 1 (Signed.rate V (originalWeights A n)))) := by
  let V := presented A n
  let Q := fun i => rawRuleLaw (symbolLaw (A i)) n
  have hq : ∀ i r,0 < Q i r := fun i => raw_positive (symbolLaw (A i)) (fun j => ENNReal.coe_pos.mpr ((A i).positive j)) n
  obtain ⟨D,_,gap⟩ := original_presentation_gap A n hg 1 (by decide) pos dims
  filter_upwards [gap] with x hx
  intro origin
  let hub := originState (lengths V) (positive V) origin
  have good : ∀ P : Paths V,ExponentialGap g D (Signed.digit V P 1 (fun i => (x i)⁻¹)) := by simpa only [Nat.cast_one,one_mul] using hx
  have mem := (group_class_buffer Q hq (lengths V) (positive V) (flips V) origin).2.1 origin
  have result := clock_dimension V Q hq origin hg (fun i => (x i)⁻¹) D good ⟨hub,mem⟩
  rw [← rate_in_physical_time V (originalWeights A n)]
  exact result

end
end BanajiYu.Signed.Tick.Payload

#print axioms BanajiYu.Signed.Tick.Payload.rate_in_physical_time
#print axioms BanajiYu.Signed.Tick.Payload.clock_dimension
#print axioms BanajiYu.Signed.Tick.Payload.original_group_dimension
