import StoppedGain
import PrefixStatistics
import MeanRateLimit

/-! Average the stopped convolution surplus at its actual rule depth. The
same upper bound on the exceptional rule probability works after the shift.
There is no independence assumption between the selected rows and that event. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

def stopLoss (L : ℕ) (rad : ℝ) :=
  (Real.log (2*(⌈(L:ℝ)+rad⌉₊:ℝ)+1)+4)+(Real.log 2+max 3 (2*(L:ℝ)+1))

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem rule_stopped_surplus (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad ε γ : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (k j m L : ℕ) (hm : 0 < m)
    (hs : b^k ≤ mesh j) (hL : mesh j ≤ (L:ℝ)*b^k) (ha : (L:ℝ) ≤ ε⁻¹)
    (ω : ℕ → R) (good : γ=0 ∨ gainsAt (ruleLaw b d p (ruleShift k ω)) m ε γ) :
    meshH (ruleLaw b d p (ruleShift k ω)) rad m + prefixHigh b d p (b^k) rad ε k j m ω*(γ*m*Real.log 2) ≤
      meshH (ruleLaw b d p ω) rad (j+m)-meshH (ruleLaw b d p ω) rad j + stopLoss L rad := by
  let π := (rulePrefix b d p k ω).toMeasure
  let θ := ruleLaw b d p (ruleShift k ω)
  let ν := ruleLaw b d p ω
  have hπ := rule_prefix_support d p hb hlt hM hr hd k ω
  have hθ := rule_bounded hb hlt hM hr d p hd (ruleShift k ω)
  have hν := rule_bounded hb hlt hM hr d p hd ω
  let instθ : IsProbabilityMeasure θ := rule_prob ..
  let instν : IsProbabilityMeasure ν := rule_prob ..
  have cut : ν = physicalSum π θ (b^k) :=
    actual_convolution_cut hb hlt (fun j => d (ω j)) (fun j => p (ω j)) (fun j => hd _) k
  have v := stopped_surplus π θ hπ hθ (pow_pos hb k) j m L hm hs hL ha good
  rw [← cut,sub_mul,← meshH_in_bits ν rad hν,← meshH_in_bits ν rad hν,← meshH_in_bits θ rad hθ] at v
  change meshH θ rad m + highInputMass π (b^k) rad hπ j m ε*(γ*m*Real.log 2) ≤
    meshH ν rad (j+m)-meshH ν rad j+stopLoss L rad
  simpa only [stopLoss,add_assoc] using v

theorem mean_stopped_surplus (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad ε γ : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (k j m L : ℕ) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hs : b^k ≤ mesh j) (hL : mesh j ≤ (L:ℝ)*b^k) (ha : (L:ℝ) ≤ ε⁻¹)
    (E : Set (ℕ → R)) (mE : MeasurableSet E)
    (good : ∀ ω ∉ E, gainsAt (ruleLaw b d p (ruleShift k ω)) m ε γ) :
    let μ := digitMeasure (fun _ : ℕ => Q)
    let H := observed Q b d p rad
    H m + ((∫ ω, prefixHigh b d p (b^k) rad ε k j m ω ∂μ) - μ.real E) * (γ*m*Real.log 2) ≤
      H (j+m)-H j + stopLoss L rad := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  let F := fun l ω => meshH (ruleLaw b d p ω) rad l
  let V := prefixHigh b d p (b^k) rad ε k j m
  let G := γ*m*Real.log 2
  let C := stopLoss L rad
  have mp := rule_shift_preserving Q k
  have hi (l) : Integrable (F l) μ := mesh_integrable ..
  have ht : Integrable (fun ω => F m (ruleShift k ω)) μ := mp.integrable_comp_of_integrable (hi m)
  have iv : Integrable V μ := prefix_high_integrable ..
  have ib : Integrable (fun ω => (F (j+m) ω-F j ω)+C) μ := ((hi _).sub (hi _)).add (integrable_const _)
  have ii : Integrable (E.indicator (fun _ => G)) μ := (integrable_const G).indicator mE
  have nonneg : 0 ≤ G := mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg _)) (Real.log_pos one_lt_two).le
  have point (ω) : F m (ruleShift k ω)+V ω*G ≤ F (j+m) ω-F j ω+C+E.indicator (fun _ => G) ω := by
    by_cases inside : ω ∈ E
    · rw [Set.indicator_of_mem inside]
      have no := rule_stopped_surplus (γ := 0) d p hb hlt hM hr hd k j m L hm hs hL ha ω (Or.inl rfl)
      simp only [zero_mul,mul_zero,add_zero] at no
      have bound : V ω*G ≤ G := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (prefix_high_bounds d p hb hlt hM hr hd (b^k) ε k j m ω).2 nonneg
      exact add_le_add no bound
    · rw [Set.indicator_of_notMem inside,add_zero]
      exact rule_stopped_surplus d p hb hlt hM hr hd k j m L hm hs hL ha ω (Or.inr (good ω inside))
  have integrated := integral_mono (ht.add (iv.mul_const G)) (ib.add ii) point
  change (∫ ω, F m (ruleShift k ω)+V ω*G ∂μ) ≤
    ∫ ω, (F (j+m) ω-F j ω+C)+E.indicator (fun _ => G) ω ∂μ at integrated
  have itv : Integrable (fun ω => V ω*G) μ := iv.mul_const G
  have idif : Integrable (fun ω => F (j+m) ω-F j ω) μ := (hi _).sub (hi _)
  rw [integral_add ht itv,integral_mul_const,integral_add ib ii,integral_add idif (integrable_const C),
    integral_sub (hi _) (hi _),integral_indicator_const G mE] at integrated
  simp only [integral_const,probReal_univ,one_smul] at integrated
  have eq : (∫ ω, F m (ruleShift k ω) ∂μ) = ∫ ω, F m ω ∂μ := by
    have h := integral_map (μ := μ) mp.measurable.aemeasurable
      (show AEStronglyMeasurable (F m) (μ.map (ruleShift k)) by rw [mp.map_eq]; exact (hi m).aestronglyMeasurable)
    rw [mp.map_eq] at h
    exact h.symm
  rw [eq,smul_eq_mul] at integrated
  change (∫ ω, F m ω ∂μ) + ((∫ ω, V ω ∂μ)-μ.real E)*G ≤
    (∫ ω, F (j+m) ω ∂μ)-(∫ ω, F j ω ∂μ)+C
  rw [sub_mul]
  linarith

end
end BanajiYu.Components

#print axioms BanajiYu.Components.rule_stopped_surplus
#print axioms BanajiYu.Components.mean_stopped_surplus
