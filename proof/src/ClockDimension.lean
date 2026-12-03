import PhysicalSource
import RetainedDimension
import UnitLaw

/-! The iid inverse theorem applies to the selected physical words on every
original lattice class. The dimension conclusion concerns the original
unthinned signed scalar law conditional on its rule path. -/
namespace BanajiYu.Signed.Tick.Payload
open Finset MeasureTheory ProbabilityTheory Prefix Mask Letters Trace Markov Mark Stage Extraction
open scoped ENNReal BigOperators
noncomputable section
local instance (X : Type*) : MeasurableSpace (Option X) := ⊤
local instance (X : Type*) : MeasurableSingletonClass (Option X) := ⟨fun _ => trivial⟩
local instance {K : Type*} {n : ℕ} : DecidableEq (Rule K n) := Classical.decEq _
variable {k n : ℕ} {g : ℝ} (V : Fin (k+1) → Coordinate n g)

def originalScalar (e : Fin (k+1) → ℝ) (s : GroupState V) (w : GFuture (RuleAt V)) :=
  let P := pathsFrom V s w
  fullScalarLaw (Real.exp (-g)) (Signed.digit V P 1 e) (Prefix.strideLaw (cuts V P 1) (probabilities V P))

def fraction (a R g : ℝ) (b ℓ p : ℕ) : ℝ := a*(((ℓ*p:ℕ):ℝ)*R)/(((b*p+ℓ*p:ℕ):ℝ)*g)

set_option maxHeartbeats 1800000 in
theorem clock_fraction (Q : (i : Fin (k+1)) → PMF (RuleAt V i)) (hq : ∀ i r,0<Q i r)
    (origin : ∀ i,RuleAt V i) (a : ℝ) (ha : 0 ≤ a) (hlt : a < 1) (hg : 0<g)
    (e : Fin (k+1) → ℝ) (D : ℝ) (gap : ∀ P : Paths V,ExponentialGap g D (Signed.digit V P 1 e)) :
    let p := groupStride (lengths V)
    let hub := originState (lengths V) (positive V) origin
    ∃ b : ℕ,∀ ℓ : ℕ,0 < ℓ → ∀ s : C Q (lengths V) (flips V) p hub,
      ∀ᵐ w ∂groupFuture Q,LowerBound (originalScalar V e s.val w)
        (ENNReal.ofReal (min 1 (fraction a (Reward.groupRate Q (lengths V) (fiberReward V)) g b ℓ p))) := by
  let L := lengths V
  let p := groupStride L
  let hub := originState L (positive V) origin
  let C0 := C Q L (flips V) p hub
  let ρ := (classPMF (groupStep Q L (flips V) p) hub (groupWeights Q L) (positive_weights Q L (positive V) hq)).toMeasure
  have pp : 0<p := prod_pos fun i _ => prod_pos fun r _ => Nat.mul_pos (by decide) ((positive V) i r)
  obtain ⟨b,hb⟩ := clock_iid_extraction Q L (positive V) (flips V) hq origin a ha hlt
  refine ⟨b,?_⟩
  intro ℓ hl s
  let Y := Raw V (ℓ*p)
  let raw := macroRead Q L (positive V) (flips V) p hub b ℓ
  let B := Stage.law Q L (positive V) (flips V) p hub (ℓ*p) (entire Q L (flips V) p hub)
  let π := tagLaw (observed ρ B) (ENNReal.ofReal a) (ENNReal.ofReal_le_one.mpr hlt.le)
  obtain ⟨U,hu⟩ := hb ℓ
  let tags := fun wu : GFuture (RuleAt V) × Seeds C0 Y => labels (emit raw) (s,wu)
  have mu : Measurable raw := (measurable_read _ _ _ _ _ _ _ _).comp (measurable_read _ _ _ _ _ _ _ _)
  have mt : Measurable tags := (measurable_labels _ (measurable_emit raw mu)).comp (measurable_const.prodMk measurable_id)
  let θ := fun w => state V (pathsFrom V s.val w)
  let t := fun h : Y => atTick V h
  have matching (wu : GFuture (RuleAt V) × Seeds C0 Y) : Matched (θ wu.1) t (tags wu) (b*p) := by
    intro j h eqn
    funext i
    exact (physical_source V Q hq p hub b ℓ s wu.1 wu.2 j h eqn i).symm
  have hgaps (w : GFuture (RuleAt V)) := physical_unit_gap V (pathsFrom V s.val w) e D (gap _)
  have hbnd : 0 < b*p+ℓ*p := Nat.add_pos_right _ (Nat.mul_pos hl pp)
  have H := retained_dimension (groupLaw V) (groupDigit V e) θ t (groupFuture Q) (future U) π tags
    hbnd hg mt (hu s) matching hgaps
  have entropy := tagged_payload_entropy V Q hq p hub ℓ (ENNReal.ofReal a) (ENNReal.ofReal_le_one.mpr hlt.le)
  rw [ENNReal.toReal_ofReal ha] at entropy
  filter_upwards [H] with w hw
  unfold originalScalar
  rw [← original_scalar_law V (pathsFrom V s.val w) e (Real.exp (-g))]
  change LowerBound _ (ENNReal.ofReal (min 1 ((∑ r,(π r).toReal*nats (letterLaw (weights V) r))/
    (((b*p+ℓ*p:ℕ):ℝ)*g)))) at hw
  rw [show (∑ r,(π r).toReal*nats (letterLaw (weights V) r)) = _ from entropy] at hw
  exact hw

end
end BanajiYu.Signed.Tick.Payload

#print axioms BanajiYu.Signed.Tick.Payload.clock_fraction
