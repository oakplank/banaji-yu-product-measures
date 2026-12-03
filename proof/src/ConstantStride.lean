import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Deterministic stopping depths in the common-contraction case of the
one-dimensional entropy argument for Banaji–Yu 4.6. -/

open Filter MeasureTheory
open scoped Topology

namespace BanajiYu.ConstantStride

/-- Every positive target scale is reached by powers of a strict contraction. -/
theorem exists_depth {a b r : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hr : 0 < r) :
    ∃ j : ℕ, a * b ^ j ≤ r := by
  have hlim : Tendsto (fun j : ℕ => a * b ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb')
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
  exact ⟨j, hj.le⟩

/-- The first depth that reaches a fixed scale, including equality. -/
noncomputable def firstDepth (a b r : ℝ) (h : ∃ j : ℕ, a * b ^ j ≤ r) : ℕ := by
  classical
  exact Nat.find h

theorem firstDepth_spec {a b r : ℝ} (h : ∃ j : ℕ, a * b ^ j ≤ r) :
    a * b ^ firstDepth a b r h ≤ r ∧
    ∀ j < firstDepth a b r h, r < a * b ^ j := by
  classical
  exact ⟨Nat.find_spec h, fun j hj => lt_of_not_ge (Nat.find_min h hj)⟩

/-- The threshold and test event can vary together. Their dependence on the
requested scale causes no change in the distribution of the shifted path. -/
theorem stopped_event_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {a b : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (events : ℕ → Set Ω) (hevents : ∀ n, MeasurableSet (events n)) (n : ℕ) :
    μ ((T^[firstDepth a b (r n) (exists_depth hb hb' (hr n))]) ⁻¹' (events n)) =
      μ (events n) :=
  (hT.iterate _).measure_preimage (hevents n).nullMeasurableSet

/-- If the normalized coarse and fine entropies converge almost surely, a
vanishing excess in probability below dimension one determines the dimension. -/
theorem dimension_of_entropy_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (coarse fine : ℕ → Ω → ℝ) {α s : ℝ}
    (hα : α ≤ 1) (hbound : α ≤ s)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n => coarse n ω) atTop (𝓝 α))
    (hf : ∀ᵐ ω ∂μ, Tendsto (fun n => fine n ω) atTop (𝓝 s))
    (hexcess : α < 1 → TendstoInMeasure μ (fun n ω => fine n ω - coarse n ω)
                          atTop (fun _ => 0)) :
    α = min 1 s := by
  rcases lt_or_eq_of_le hα with hlt | heq
  · obtain ⟨ns, hns, hsub⟩ := (hexcess hlt).exists_seq_tendsto_ae
    have hzero : ∀ᵐ _ω ∂μ, s - α = 0 := by
      filter_upwards [hf, hc, hsub] with ω hfω hcω hsubω
      exact tendsto_nhds_unique ((hfω.sub hcω).comp hns.tendsto_atTop) hsubω
    obtain ⟨_, h⟩ := hzero.exists
    have he : s = α := sub_eq_zero.mp h
    rw [he, min_eq_right hα]
  · rw [← heq, min_eq_left hbound]

end BanajiYu.ConstantStride

#print axioms BanajiYu.ConstantStride.exists_depth
#print axioms BanajiYu.ConstantStride.firstDepth_spec
#print axioms BanajiYu.ConstantStride.stopped_event_mass
#print axioms BanajiYu.ConstantStride.dimension_of_entropy_limits
