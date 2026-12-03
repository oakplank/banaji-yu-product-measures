import PathInformation
import GeometricBalls
import CoupledPrefix

/-! Exhaust the original letter law by good tails of the information event.
Each restricted scalar law has a geometric Frostman bound. -/
namespace BanajiYu.TailMass
open Finset MeasureTheory ProbabilityTheory Metric Prefix Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {D : ℕ → Type*} [∀ j,Fintype (D j)] [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)]

theorem scalar_null_of_path_information {b M τ : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M)
    (K : ℕ) (hK : M/(1-b)+1 ≤ K) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (hd : ∀ j a, |d j a| ≤ M) (s : ℝ≥0) (hs : 0 < s)
    (cost : Real.exp (-τ)*(2*(K:ℝ)+1) ≤ b^(s:ℝ))
    (typical : ∀ᵐ w ∂(digitMeasure p), ∀ᶠ k : ℕ in atTop,
      binProduct b d p (fun i : Fin k => w i) ≤ Real.exp (-τ*k)) :
    ∀ E : Set ℝ, MeasurableSet E → dimH E < (s:ℝ≥0∞) → fullScalarLaw b d p E = 0 := by
  let P := digitMeasure p
  let X := fun w : (j : ℕ) → D j => ∑' j, b^j*d j (w j)
  have mX : Measurable X := Measurable.tsum fun j => measurable_const.mul
    ((measurable_of_finite (d j)).comp (measurable_pi_apply j))
  let G := fun l : ℕ => {w : (j : ℕ) → D j | ∀ k ≥ l,
    binProduct b d p (fun i : Fin k => w i) ≤ Real.exp (-τ*k)}
  have full : ∀ᵐ w ∂P, ∃ l, w ∈ G l := typical.mono fun _ hw => eventually_atTop.mp hw
  intro E mE low
  have pieces (l : ℕ) : P (X ⁻¹' E ∩ G l) = 0 := by
    let ν := (P.restrict (G l)).map X
    have ball (k : ℕ) (hk : l ≤ k) (y : ℝ) : ν.real (closedBall y (b^k)) ≤ (b^(s:ℝ))^k := by
      change ((P.restrict (G l)).map X (closedBall y (b^k))).toReal ≤ _
      rw [Measure.map_apply mX measurableSet_closedBall,Measure.restrict_apply (mX measurableSet_closedBall)]
      change P.real (X ⁻¹' closedBall y (b^k) ∩ G l) ≤ _
      let v := Real.exp (-τ*k)
      calc
        _ ≤ P.real {w | |X w-y| ≤ b^k ∧ binProduct b d p (fun i : Fin k => w i) ≤ v} := by
          refine measureReal_mono ?_ (measure_ne_top P _)
          intro w hw
          exact ⟨by simpa only [← Real.dist_eq] using Metric.mem_closedBall.mp hw.1,hw.2 k hk⟩
        _ ≤ v*(2*(K:ℝ)+1)^k := restricted_series hb hlt hM K hK d p hd k y v (Real.exp_pos _).le
        _ = (Real.exp (-τ)*(2*(K:ℝ)+1))^k := by rw [mul_pow,← Real.exp_nat_mul]; dsimp [v]; rw [mul_comm (-τ)]
        _ ≤ (b^(s:ℝ))^k := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by positivity)) cost k
    have z := null_of_geometric_balls ν hb hlt l s hs ball low
    change (P.restrict (G l)).map X E = 0 at z
    rwa [Measure.map_apply mX mE,Measure.restrict_apply (mX mE)] at z
  change P.map X E = 0
  rw [Measure.map_apply mX mE]
  apply measure_mono_null (t := (⋃ l, X ⁻¹' E ∩ G l) ∪ {w | ¬∃ l, w ∈ G l}) _ (measure_union_null
    (measure_iUnion_null pieces) (show P {w | ¬∃ l, w ∈ G l} = 0 from full))
  intro w hw
  by_cases h : ∃ l, w ∈ G l
  · obtain ⟨l,hl⟩ := h
    exact Or.inl (Set.mem_iUnion.mpr ⟨l,hw,hl⟩)
  · exact Or.inr h

end
end BanajiYu.TailMass

#print axioms BanajiYu.TailMass.scalar_null_of_path_information
