import ThinPower

/-! A positive density of genuine signed swaps gives a power bound for
the conditional binary law at every interval and radius. -/
namespace BanajiYu.Signed.Thin
open Set Finset Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology
noncomputable section

theorem measurable_binary (a : ℕ → ℝ) : Measurable (binary a) :=
  Measurable.tsum fun j => (measurable_of_finite (bit (a j))).comp (measurable_pi_apply j)

def binaryLaw (a : ℕ → ℝ) := coins.map (binary a)
instance (a : ℕ → ℝ) : IsProbabilityMeasure (binaryLaw a) :=
  ⟨by rw [binaryLaw,Measure.map_apply (measurable_binary a) MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem density_power {a : ℕ → ℝ} (summ : Summable fun j => |a j|) {D ρ θ : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hlt : ρ < 1) (hθ : 0 < θ)
    (density : ∀ᶠ n : ℕ in atTop,θ*n ≤ (markedPrefix a n).card)
    (low : ∀ j,a j ≠ 0 → D*ρ^j ≤ |a j|)
    (decay : ∀ j,a j ≠ 0 → ∀ k : ℕ,|a (k+(j+1))| ≤ (|a j|/4)*(1/4:ℝ)^k) :
    let s := θ*Real.log 2/(-Real.log ρ)
    0 < s ∧ ∃ K : ℝ≥0,∀ y r,0 < r → binaryLaw a (ball y r) ≤ ENNReal.ofReal ((K:ℝ)*r^s) := by
  let s := θ*Real.log 2/(-Real.log ρ)
  have logr := Real.log_neg hρ hlt
  have log2 := Real.log_pos one_lt_two
  have hs : 0 < s := div_pos (mul_pos hθ log2) (neg_pos.mpr logr)
  have eqn : s*Real.log ρ= -(θ*Real.log 2) := by
    dsimp [s]
    field_simp [logr.ne]
  refine ⟨hs,geometric_power (binaryLaw a) (by positivity : 0 < D/3) hρ hlt hs ?_⟩
  filter_upwards [density] with n count
  intro y
  have each (j) (hj : j ∈ markedPrefix a n) : 2*(D/3*ρ^n) ≤ 2/3*|a j| := by
    obtain ⟨lt,ne⟩ := mem_filter.mp hj
    have p := pow_le_pow_of_le_one hρ.le hlt.le (mem_range.mp lt).le
    linarith [low j ne,mul_le_mul_of_nonneg_left p hD.le]
  have bound := binary_ball summ n (D/3*ρ^n) y each (fun j hj => decay j (mem_filter.mp hj).2)
  have real := ENNReal.toReal_mono (by finiteness) bound
  change ((coins.map (binary a)) (ball y (D/3*ρ^n))).toReal ≤ _
  rw [Measure.map_apply (measurable_binary a) measurableSet_ball]
  refine real.trans ?_
  simp only [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  apply (Real.log_le_log_iff (pow_pos (by norm_num : 0 < (2:ℝ)⁻¹) _)
    (pow_pos (Real.rpow_pos_of_pos hρ s) _)).mp
  rw [Real.log_pow,Real.log_inv,Real.log_pow,Real.log_rpow hρ,eqn]
  nlinarith only [mul_le_mul_of_nonneg_right count log2.le]

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.density_power
