import StationaryStatistics
import EntropyRate

/-! Blocking one phase orbit keeps its true product law. Its first-block
bin entropy is bounded below by the entropy of the observed infinite law. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)]
  [∀ u,MeasurableSingletonClass (A u)] (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

def word (N : ℕ) (w : Ω) (i : Fin N) := T^[i.val] w
abbrev blockD (N : ℕ) (b : ℝ) (w : Ω) := groupD N b d (word T N w)
abbrev blockP (N : ℕ) (w : Ω) := groupP N p (word T N w)
abbrev blockH (N : ℕ) (b : ℝ) (w : Ω) := binEntropy (b^N) (blockD T d N b w) (blockP T p N w)

omit [MeasurableSpace Ω] in
theorem blocked_law (N : ℕ) [NeZero N] {b M : ℝ} (hb : 0<b) (hlt : b<1) (hd : ∀ u w,|d u w| ≤ M)
    (w : Ω) : law T d p b w = law (T^[N]) (blockD T d N b) (blockP T p N) (b^N) w := by
  change ruleLaw b d p (orbit T w) = ruleLaw (b^N) (groupD N b d) (groupP N p) (fun t => word T N ((T^[N])^[t] w))
  apply (grouped_rule_scalar N hb hlt d p hd (orbit T w)).trans
  apply congrArg (ruleLaw (b^N) (groupD N b d) (groupP N p))
  funext t i
  change T^[t*N+i.val] w = T^[i.val] ((T^[N])^[t] w)
  rw [← Function.iterate_mul,← Function.iterate_add_apply]
  rw [Nat.mul_comm t N,Nat.add_comm]

theorem mesh_int {P : Measure Ω} [IsFiniteMeasure P] (ν : Ω → Measure ℝ) (mn : MeasurableLaw ν)
    (prob : ∀ w,IsProbabilityMeasure (ν w)) (rad : ℝ) (j : ℕ) :
    Integrable (fun w => meshH (ν w) rad j) P := by
  apply integrable_of_range (mesh_meas ν mn rad j)
  intro w
  let pr := prob w
  exact mesh_envelope (ν w) rad j

theorem observe_block {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ) [NeZero N] {b M rad : ℝ}
    (hb : 0<b) (hlt : b<1) (hM : 0≤M) (hr : M/(1-b) ≤ rad) (hd : ∀ u w,|d u w| ≤ M)
    (mn : MeasurableLaw (law T d p b)) (ih : Integrable (blockH T d p N b) P)
    (j : ℕ) (scale : (rad+1)*b^N ≤ mesh j) :
    (∫ w,meshH (law T d p b w) rad j ∂P) ≤ (∫ w,blockH T d p N b w ∂P)+Real.log 3 := by
  let β := b^N
  have hb' : β < 1 := pow_lt_one₀ hb.le hlt (NeZero.ne N)
  have pos := sub_pos.mpr hb'
  have hrad := (div_nonneg hM (sub_pos.mpr hlt).le).trans hr
  have eqR : rad*(1-β)/(1-β) = rad := mul_div_cancel_right₀ _ pos.ne'
  have bd (v : Ω) (z : Letters A (word T N v)) : |blockD T d N b v z| ≤ rad*(1-β) :=
    finite_block_bound N hb _ (fun i => (hd _ (z i)).trans ((div_le_iff₀ (sub_pos.mpr hlt)).mp hr))
  have point (w : Ω) : meshH (law T d p b w) rad j ≤ blockH T d p N b w + Real.log 3 := by
    let pr : IsProbabilityMeasure (law T d p b w) := rule_prob b d p (orbit T w)
    rw [meshH_in_bits (law T d p b w) _ (rule_bounded hb hlt hM hr d p hd (orbit T w)),blocked_law T d p N hb hlt hd w]
    exact observed_first_block (pow_pos hb N) hb' (mul_nonneg hrad pos.le)
      (fun t => blockD T d N b ((T^[N])^[t] w)) (fun t => blockP T p N ((T^[N])^[t] w))
      (fun t => bd _) j (by change (rad*(1-β)/(1-β)+1)*β ≤ mesh j; rw [eqR]; exact scale)
  calc
    _ ≤ ∫ w,blockH T d p N b w + Real.log 3 ∂P :=
      integral_mono (mesh_int _ mn (fun w => rule_prob b d p (orbit T w)) rad j) (ih.add (integrable_const _)) point
    _ = _ := by rw [integral_add ih (integrable_const _)]; simp

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.blocked_law
#print axioms BanajiYu.Stationary.observe_block
