import WordCollision
import WordMassLimit
import CollisionEntropy

/-! The original Fourier correlation exponent bounds the actual finite
type–cell collision probability at a typical word scale. -/
namespace BanajiYu.Signed.Threshold
open Finset Filter MeasureTheory ProbabilityTheory Prefix
open scoped Topology BigOperators ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (S : System ι) (p : PMF ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (stat : μ = ∑ a,p a • μ.map (S.map a).eval)

include stat

theorem good_energy {B s c : ℝ} (hB : 0≤B) (bounded : ∀ᵐ x ∂μ,|x|≤B) (hs : 0≤s)
    (corr : s<lowerCorrelationDimension μ) (hc : 0<c) : ∃ K > (0:ℝ),∀ᶠ n : ℕ in atTop,
    (∑ w ∈ shortWords S n c,(iidWord p n w).toReal*
      (((iidWord p n).map (typeCell S)) (typeCell S w)).toReal) ≤ K*Real.exp (-(n:ℝ)*(c*s)) := by
  obtain ⟨C,hC,r₀,h₀,bound⟩ := close_pair_growth_of_lt_correlationDimension μ hs corr
  let L := 1+2*B
  have hL : 0<L := by dsimp [L]; linarith
  have tends : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)*c)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  have scale : Tendsto (fun n : ℕ => L*Real.exp (-(n:ℝ)*c)) atTop (𝓝 0) := by simpa using tends.const_mul L
  refine ⟨C*L^s,mul_pos hC (Real.rpow_pos_of_pos hL s),?_⟩
  filter_upwards [scale.eventually_lt_const h₀] with n hn
  have e := original_matched_collision S p μ stat n B (Real.exp (-(n:ℝ)*c)) bounded
  apply (e.trans (bound _ (mul_pos hL (Real.exp_pos _)) hn.le)).trans_eq
  rw [Real.mul_rpow hL.le (Real.exp_pos _).le,← Real.exp_mul,mul_assoc (-(n:ℝ)) c,mul_assoc]

theorem word_entropy_observation {B s c : ℝ} (hB : 0≤B) (bounded : ∀ᵐ x ∂μ,|x|≤B) (hs : 0≤s)
    (corr : s<lowerCorrelationDimension μ) (hc : 0<c) : ∃ K > (0:ℝ),∀ᶠ n : ℕ in atTop,
    shortMass S p n c * Real.log (shortMass S p n c/(K*Real.exp (-(n:ℝ)*(c*s)))) ≤
      nats ((iidWord p n).map (typeCell S)) := by
  obtain ⟨K,hK,energy⟩ := good_energy S p μ stat hB bounded hs corr hc
  refine ⟨K,hK,?_⟩
  filter_upwards [energy] with n hn
  exact entropy_of_restricted_collision (iidWord p n) (typeCell S)
    (fun u v eqn => iidWord_eq_of_type p (congrArg Prod.fst eqn)) (shortWords S n c) _
    (mul_pos hK (Real.exp_pos _)) hn

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.good_energy
#print axioms BanajiYu.Signed.Threshold.word_entropy_observation
