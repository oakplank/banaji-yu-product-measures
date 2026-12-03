import WordEnergy
import KeyRate

/-! Under the original correlation-dimension hypothesis the retained
weighted mean log branching is large at every sufficiently long word length. -/
namespace BanajiYu.Signed.Threshold
open Finset Filter MeasureTheory ProbabilityTheory Prefix
open scoped Topology BigOperators ENNReal
noncomputable section

theorem finite_information_limit (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 1)) (a K : ℝ) (hK : 0<K) :
    Tendsto (fun n : ℕ => g n*Real.log (g n/(K*Real.exp (-(n:ℝ)*a)))/n) atTop (𝓝 a) := by
  have logs := (Real.continuousAt_log one_ne_zero).tendsto.comp hg
  have decay : Tendsto (fun n : ℕ => (Real.log (g n)-Real.log K)/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (logs.sub_const (Real.log K)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have near := hg.mul (decay.add_const a)
  rw [zero_add,one_mul] at near
  apply near.congr'
  filter_upwards [hg.eventually_const_lt zero_lt_one,eventually_gt_atTop (0:ℕ)] with n hp hn
  have nz : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Real.log_div hp.ne' (mul_pos hK (Real.exp_pos _)).ne',Real.log_mul hK.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : System ι) (p : PMF ι)
    (q : ℕ) (hq : 0<q) (μ : Measure ℝ) [IsProbabilityMeasure μ] (stat : μ = ∑ a,p a • μ.map (S.map a).eval)

def branchMean (t : Word ι 2) (n : ℕ) :=
  ∑ w : Word ι n,(iidWord p n w).toReal*Real.log (Fintype.card (Choice S q (⟨t,w⟩ : Rule ι n)))

include stat hq in
theorem branch_per_symbol {B s c a : ℝ} (hB : 0≤B) (bounded : ∀ᵐ x ∂μ,|x| ≤ B) (hs : 0≤s)
    (corr : s<lowerCorrelationDimension μ) (hc : 0<c) (hχ : c < meanLength S p) (ha : a<c*s) :
    ∀ᶠ n : ℕ in atTop,∀ t : Word ι 2,a < branchMean S p q t n/n := by
  let inst : Nonempty ι := ⟨Classical.choose p.support_nonempty⟩
  obtain ⟨K,hK,obs⟩ := word_entropy_observation S p μ stat hB bounded hs corr hc
  let g := fun n => shortMass S p n c
  have rate := (finite_information_limit g (short_mass_limit S p hχ) (c*s) K hK).sub (key_cost_limit S q hq)
  rw [sub_zero] at rate
  filter_upwards [rate.eventually_const_lt ha,obs] with n ht hn
  intro t
  have bound := div_le_div_of_nonneg_right (hn.trans (original_rank_entropy S q p t n)) (Nat.cast_nonneg (α := ℝ) n)
  rw [add_div] at bound
  change a<g n*Real.log (g n/(K*Real.exp (-(n:ℝ)*(c*s))))/n-Real.log (2*(keyCount S q n:ℝ))/n at ht
  change g n*Real.log (g n/(K*Real.exp (-(n:ℝ)*(c*s))))/n ≤ branchMean S p q t n/n+_ at bound
  linarith

include stat hq in
theorem original_branch_rate {B d : ℝ} (hB : 0≤B) (bounded : ∀ᵐ x ∂μ,|x| ≤ B) (hd : 0≤d)
    (corr : d<lowerCorrelationDimension μ) :
    ∀ᶠ n : ℕ in atTop,∀ t : Word ι 2,d < branchMean S p q t n/(((n:ℝ)+2)*meanLength S p) := by
  let χ := meanLength S p
  have hp : 0<χ := meanLength_pos S p
  obtain ⟨s,hds,hs⟩ := exists_between corr
  have hsp := hd.trans_lt hds
  have bot : d*χ/s < χ := (div_lt_iff₀ hsp).mpr (by nlinarith [mul_lt_mul_of_pos_right hds hp])
  obtain ⟨c,hc,hcχ⟩ := exists_between bot
  have cp : 0<c := (div_nonneg (mul_nonneg hd hp.le) hsp.le).trans_lt hc
  obtain ⟨a,ha,hsup⟩ := exists_between ((div_lt_iff₀ hsp).mp hc)
  have slack := branch_per_symbol S p q hq μ stat hB bounded hsp.le hs cp hcχ hsup
  have overhead : Tendsto (fun n : ℕ => d*χ*(1+2/(n:ℝ))) atTop (𝓝 (d*χ)) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_add 1).const_mul (d*χ)
  filter_upwards [overhead.eventually_lt_const ha,slack,eventually_gt_atTop (0:ℕ)] with n small h npos
  intro t
  have hn : 0<(n:ℝ) := by exact_mod_cast npos
  have big := (lt_div_iff₀ hn).mp (h t)
  change d < branchMean S p q t n/(((n:ℝ)+2)*χ)
  rw [lt_div_iff₀ (mul_pos (by positivity) hp)]
  have lower := mul_lt_mul_of_pos_right small hn
  have align : d*χ*(1+2/(n:ℝ))*(n:ℝ)=d*(((n:ℝ)+2)*χ) := by field_simp
  rw [align] at lower
  exact lower.trans big

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.finite_information_limit
#print axioms BanajiYu.Signed.Threshold.original_branch_rate
