import StationaryInverse
import StationaryCoarse

/-! The actual scalar entropy rate on an ergodic phase system. Digit
choices are independent only after fixing the phase trajectory. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem scalar_rate {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)]
    [∀ u,MeasurableSingletonClass (A u)] (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))
    (erg : ∀ N : ℕ,N≠0 → Ergodic (T^[N]) P) {τ M rad D : ℝ}
    (hτ : 0<τ) (hM : 0≤M) (hr : M/(1-Real.exp (-τ)) ≤ rad) (hdiam : 1≤2*rad)
    (hd : ∀ v z,|d v z| ≤ M) (reg : BlockRegular T d p (Real.exp (-τ)))
    (inte : Integrable (fun w => nats (p w)) P)
    (gap : ∀ᵐ w ∂P, ExponentialGap τ D (fun j => d (T^[j] w))) :
    upperRate P (law T d p (Real.exp (-τ))) rad / Real.log 2 = min 1 ((∫ u,nats (p u) ∂P)/τ) := by
  let b := Real.exp (-τ)
  let α := upperRate P (law T d p b) rad / Real.log 2
  let s := (∫ u,nats (p u) ∂P)/τ
  let q := ⌈D/τ⌉₊+1
  have hq : 0 < q := Nat.zero_lt_succ _
  have fineScale : D/τ < ((q+1:ℕ):ℝ) := by dsimp [q]; push_cast; linarith [Nat.le_ceil (D/τ)]
  let F := fun l (n : ℕ) (ω : Ω) => fineBits (2*rad) τ l (fun j => d (T^[j] ω)) (fun j => p (T^[j] ω)) n/n
  have lg := Real.log_pos one_lt_two
  have cap : α ≤ 1 := (div_le_one lg).mpr (obs_bounds (P := P) (law T d p b) reg.kernel (fun w => rule_prob b d p (orbit T w)) rad).2.1
  have erg1 : Ergodic T P := by simpa only [Function.iterate_one] using erg 1 one_ne_zero
  have mean : ∀ᵐ w ∂P,Tendsto (fun k : ℕ => (∑ i ∈ range k,nats (p (T^[i] w)))/k) atTop (𝓝 (∫ u,nats (p u) ∂P)) := by
    simpa only [birkhoffAverage,birkhoffSum,smul_eq_mul,div_eq_inv_mul] using FractalGeometry.Ergodic.birkhoff_ergodic erg1 inte
  have hb : 0<b := Real.exp_pos _
  have hlt : b<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  have low := block_windows T d p erg hb hlt hM hr hd reg
  have fine : ∀ᵐ ω ∂P, Tendsto (fun n => F q n ω) atTop (𝓝 s) := by
    filter_upwards [gap,mean] with ω hg hm
    exact fine_entropy_limit hdiam hτ q fineScale _ _ hg hm
  have coarse := coarse_probability T d p hτ hM hr hdiam hd reg.kernel low
  obtain ⟨z,hz,zc⟩ := coarse.exists_seq_tendsto_ae
  have dom (n : ℕ) (ω : Ω) : F 0 n ω ≤ F q n ω := by
    let k := depth (2*rad) τ n
    let π := (rulePrefix b d p k (orbit T ω)).toMeasure
    have h := prefix_extra_nonneg d p hb hlt hM hr hd k n (q*n) (orbit T ω)
    change 0 ≤ (dyadicBits π (n+q*n)-dyadicBits π n)*Real.log 2 at h
    have lt' := sub_nonneg.mp (nonneg_of_mul_nonneg_left h lg)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    change dyadicBits π ((0+1)*n) ≤ dyadicBits π ((q+1)*n)
    simpa only [Nat.add_mul,Nat.one_mul,Nat.zero_mul,Nat.zero_add,Nat.add_comm (q*n) n] using lt'
  have upper : α ≤ s := by
    obtain ⟨ω,hc,hf⟩ := (zc.and fine).exists
    exact le_of_tendsto_of_tendsto hc (hf.comp hz.tendsto_atTop) (Eventually.of_forall fun n => dom (z n) ω)
  change α = min 1 s
  by_cases sub : α < 1
  · have below : upperRate P (law T d p b) rad < Real.log 2 := by simpa using (div_lt_iff₀ lg).mp sub
    have inv := bits_inverse T d p erg1.toMeasurePreserving hτ hM hr hdiam hd reg.kernel low q hq below
    obtain ⟨z',hz',hi⟩ := (inv.comp hz.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ω,hc,hf,hinv⟩ := (zc.and (fine.and hi)).exists
    have both := ((hf.comp hz.tendsto_atTop).comp hz'.tendsto_atTop).sub (hc.comp hz'.tendsto_atTop)
    have same : s-α=0 := tendsto_nhds_unique both hinv
    rw [min_eq_right (by linarith)]
    linarith
  · rw [show α=1 from le_antisymm cap (le_of_not_gt sub)] at upper ⊢
    exact (min_eq_left upper).symm

theorem continuous_phase_rate {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ v,Fintype (A v)] [∀ v,MeasurableSpace (A v)] [∀ v,MeasurableSingletonClass (A v)]
    (T : Ω → Ω) (erg : ∀ N : ℕ,N≠0 → Ergodic (T^[N]) P) (r : Ω → R) (mr : Measurable r)
    (p : (v : R) → PMF (A v)) (d : Ω → (v : R) → A v → ℝ) (md : ∀ v z,Measurable fun w => d w v z)
    {τ M rad D : ℝ} (hτ : 0<τ) (hM : 0≤M) (hr : M/(1-Real.exp (-τ)) ≤ rad) (hdiam : 1≤2*rad)
    (hd : ∀ w z,|d w (r w) z| ≤ M)
    (gap : ∀ᵐ w ∂P, ExponentialGap τ D (fun j => d (T^[j] w) (r (T^[j] w)))) :
    upperRate P (law T (fun w => d w (r w)) (fun w => p (r w)) (Real.exp (-τ))) rad / Real.log 2 =
      min 1 ((∫ u,nats (p (r u)) ∂P)/τ) := by
  have erg1 : Ergodic T P := by simpa only [Function.iterate_one] using erg 1 one_ne_zero
  apply scalar_rate T _ _ erg hτ hM hr hdiam hd (phase_block_regular T erg1.measurable r mr p d md _) _ gap
  obtain ⟨C,hC⟩ := (Set.finite_range (fun v => ‖nats (p v)‖)).bddAbove
  exact Integrable.of_bound ((measurable_of_finite (fun v => nats (p v))).comp mr).aestronglyMeasurable C
    (Eventually.of_forall fun w => hC ⟨r w,rfl⟩)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.scalar_rate
#print axioms BanajiYu.Stationary.continuous_phase_rate
