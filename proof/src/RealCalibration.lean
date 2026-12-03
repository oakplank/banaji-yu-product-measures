import RealSource

/-! Every fixed nonzero rescaling of the original reciprocal coefficients
still gives the predicted scalar entropy. This includes a fixed vector of
initial age corrections. The original fresh word means determine the rate. -/
namespace BanajiYu.Signed.RealClock
open Finset Filter MeasureTheory ProbabilityTheory Prefix Stationary
open scoped Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ)

theorem calibrated_original_rate (p : Weights C) (P : Measure (Paths C)) [IsProbabilityMeasure P]
    (erg : ∀ N : ℕ,N ≠ 0 → Ergodic ((step C τ hτ.le)^[N]) P) (typ : ∀ᵐ w ∂P,Typical C p w)
    (adjust : Fin (k+1) → ℝ) (hn : ∀ i,adjust i ≠ 0)
    (μ : Fin (k+1) → Measure ℝ) (hm : ∀ i,SelfSimilarLaw (μ i)) (hpos : ∀ i,(μ i).support ⊆ Set.Ioi 0)
    (hκ : ∀ i,0 < lowerCorrelationDimension (μ i)) :
    ∀ᵐ x ∂Measure.pi μ,∃ R₀ > (0:ℝ),∀ rad ≥ R₀,
      Tendsto (fun j : ℕ => (observation P (projectedLaw C τ hτ (fun i => adjust i*(x i)⁻¹)) rad j/j)/Real.log 2)
        atTop (𝓝 (min 1 (originalRate C p))) := by
  classical
  let T := step C τ hτ.le
  let r := shape C τ
  let d := vectorDigit C τ
  let g := fun w v (z : Picks C τ v) i => adjust i*d w v z i
  let M := (∑ i,|adjust i|)*digitBound C τ
  let L := univ.inf' (univ_nonempty : (univ : Finset (Fin (k+1))).Nonempty) (fun i => |adjust i|)
  have hL : 0<L := (lt_inf'_iff _).mpr (fun i _ => abs_pos.mpr (hn i))
  have small : ∀ᶠ m : ℕ in atTop,Real.exp (-(m:ℝ)) ≤ L :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually_lt_const hL).mono (fun _ h => h.le)
  have factor (w : Paths C) (m : ℕ) (u : SampleWord C τ hτ.le w m) (i : Fin (k+1)) :
      coordinatePrefix T r g (Real.exp (-τ)) w m u i = adjust i*coordinatePrefix T r d (Real.exp (-τ)) w m u i := by
    rw [coordinatePrefix,coordinatePrefix,mul_sum]
    exact sum_congr rfl fun a _ => by dsimp only [g]; ring
  have gap (w : Paths C) : ∀ᶠ m : ℕ in atTop,∀ u v : SampleWord C τ hτ.le w m,u ≠ v → ∃ i,
      Real.exp (-(τ+1)*m) ≤ |coordinatePrefix T r g (Real.exp (-τ)) w m u i-coordinatePrefix T r g (Real.exp (-τ)) w m v i| := by
    filter_upwards [small] with m sm
    intro u v ne
    obtain ⟨i,hi⟩ := original_real_vector_gap C τ hτ.le w u v ne
    refine ⟨i,?_⟩
    rw [factor,factor,← mul_sub,abs_mul,show -(τ+1)*(m:ℝ) = -(m:ℝ)+ -τ*m by ring,Real.exp_add]
    exact mul_le_mul (sm.trans (inf'_le _ (mem_univ i))) hi (Real.exp_pos _).le (abs_nonneg _)
  have pos : 0≤M := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (digitBound_nonneg ..)
  have md (v) (z : Picks C τ v) (i) : Measurable fun w => g w v z i :=
    measurable_const.mul (measurable_vectorDigit C τ v z i)
  have bound (w z i) : |g w (r w) z i| ≤ M := by
    rw [show g w (r w) z i=adjust i*d w (r w) z i from rfl,abs_mul]
    exact mul_le_mul (single_le_sum (fun a _ => abs_nonneg (adjust a)) (mem_univ i))
      (vectorDigit_bound C τ w _ z i) (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have obs := physical_observation_rate T erg r (measurable_shape C τ) (shapeLaw C τ) g md hτ
    (show 0<τ+1 by linarith) pos bound μ hm hpos hκ (Eventually.of_forall gap)
  have et : Ergodic T P := by simpa only [Function.iterate_one] using erg 1 one_ne_zero
  have eqn := stationary_reward C τ hτ P et _ _ (meanRoof_pos C p) (typ.mono fun _ hw => hw.1) (typ.mono fun _ hw => hw.2)
  change (∫ w,nats (shapeLaw C τ (r w)) ∂P)/τ = originalRate C p at eqn
  rw [eqn] at obs
  filter_upwards [obs] with x hx
  have eqd : projected r g (fun i => (x i)⁻¹) = projected r d (fun i => adjust i*(x i)⁻¹) := by
    funext w z
    exact sum_congr rfl fun i _ => by dsimp [g]; ring
  rw [eqd] at hx
  exact hx

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.calibrated_original_rate
