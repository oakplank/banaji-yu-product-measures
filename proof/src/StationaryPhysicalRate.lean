import PhasePhysical
import StationaryScalarRate

/-! Starting with the original reciprocal laws, a separated system of
physical vector words has the full predicted scalar entropy rate under an
ergodic sampling map. The conclusion is a limit of actual observations. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components Signed
open scoped ENNReal Topology BigOperators
noncomputable section

theorem physical_observation_rate {Ω R : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] {A : R → Type*} [∀ v,Fintype (A v)]
    [∀ v,Nonempty (A v)] [∀ v,MeasurableSpace (A v)] [∀ v,MeasurableSingletonClass (A v)] {k : ℕ}
    (T : Ω → Ω) (erg : ∀ N : ℕ,N ≠ 0 → Ergodic (T^[N]) P) (r : Ω → R) (mr : Measurable r)
    (p : (v : R) → PMF (A v)) (d : Ω → (v : R) → A v → Fin (k+1) → ℝ)
    (md : ∀ v z i,Measurable fun w => d w v z i) {τ S M : ℝ} (hτ : 0<τ) (hS : 0<S) (hM : 0≤M)
    (hd : ∀ w z i,|d w (r w) z i| ≤ M)
    (μ : Fin (k+1) → Measure ℝ) (hm : ∀ i,SelfSimilarLaw (μ i)) (hpos : ∀ i,(μ i).support ⊆ Set.Ioi 0)
    (hκ : ∀ i,0 < lowerCorrelationDimension (μ i))
    (gap : ∀ᵐ w ∂P,∀ᶠ m : ℕ in atTop,∀ u v : physicalWord (A := A) T r w m,u ≠ v → ∃ i,
      Real.exp (-S*m) ≤ |coordinatePrefix T r d (Real.exp (-τ)) w m u i-coordinatePrefix T r d (Real.exp (-τ)) w m v i|) :
    ∀ᵐ x ∂Measure.pi μ,∃ R₀ > (0:ℝ),∀ rad ≥ R₀,
      Tendsto (fun j : ℕ => (observation P (law T (projected r d (fun i => (x i)⁻¹)) (fun w => p (r w))
        (Real.exp (-τ))) rad j/j)/Real.log 2) atTop (𝓝 (min 1 ((∫ w,nats (p (r w)) ∂P)/τ))) := by
  have et : Ergodic T P := by simpa only [Function.iterate_one] using erg 1 one_ne_zero
  obtain ⟨D,_,sep⟩ := physical_phase_gap T r d P et.measurable mr md hS μ hm hpos hκ gap
  filter_upwards [sep] with x hx
  let e := fun i => (x i)⁻¹
  let b := Real.exp (-τ)
  let g := fun (w : Ω) (v : R) (z : A v) => ∑ i,d w v z i*e i
  let ν := law T (projected r d e) (fun w => p (r w)) b
  let B := M*(∑ i,|e i|)
  have B0 : 0≤B := mul_nonneg hM (sum_nonneg fun _ _ => abs_nonneg _)
  have bound (w : Ω) (z : A (r w)) : |g w (r w) z| ≤ B := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show B = M*∑ i,|e i| from rfl,mul_sum]
    exact sum_le_sum (fun i _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_right (hd w z i) (abs_nonneg _)))
  have mg (v : R) (z : A v) : Measurable (fun w => g w v z) :=
    univ.measurable_fun_sum fun i _ => (md v z i).mul_const _
  refine ⟨max 1 (B/(1-b)),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro rad hrad
  have hr := (le_max_right (1:ℝ) (B/(1-b))).trans hrad
  have diam : 1≤2*rad := by linarith [(le_max_left (1:ℝ) (B/(1-b))).trans hrad]
  have form := continuous_phase_rate T erg r mr p g mg hτ B0 hr diam bound hx
  have reg := phase_block_regular T et.measurable r mr p g mg b
  have hb : 0<b := Real.exp_pos _
  have hlt : b<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  have win := block_windows T (projected r d e) (fun w => p (r w)) erg hb hlt B0 hr bound reg
  have lim := mean_limit ν reg.kernel (fun w => rule_prob b (projected r d e) (fun z => p (r z)) (orbit T w))
    (fun w => rule_bounded hb hlt B0 hr (projected r d e) (fun z => p (r z)) bound (orbit T w)) win
  change upperRate P ν rad / Real.log 2 = _ at form
  rw [← form]
  exact lim.div_const (Real.log 2)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.physical_observation_rate
