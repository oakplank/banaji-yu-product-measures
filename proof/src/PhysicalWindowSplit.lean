import PhysicalThickLaw
import PhysicalSlopeWindows

/-! At each chosen physical slope, the true thick law splits into a
one-scale interval-bounded part and exponentially small discarded mass. -/
namespace BanajiYu.Chart
open Set Filter Finset MeasureTheory ProbabilityTheory Prefix Components TailMass Stationary Signed.RealClock Signed.Thin
open scoped ENNReal Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ)

abbrev windowValue (e : Fin (k+1) → ℝ) (N : ℕ) (w : Paths C) (j : ℕ) :=
  fun z : (i : ℕ) → (a : Fin N) → Picks C τ (shape C τ (word (step C τ hτ.le) N (windowStart C τ hτ N w j i) a)) => ∑' i : ℕ,(Real.exp (-τ)^N)^i*windowDigit C τ hτ e N w j i (z i)

theorem measurable_windowValue (e : Fin (k+1) → ℝ) (N : ℕ) (w : Paths C) (j : ℕ) :
    Measurable (windowValue C τ hτ e N w j) := Measurable.tsum fun i => measurable_const.mul
      ((measurable_of_finite (windowDigit C τ hτ e N w j i)).comp (measurable_pi_apply i))

theorem window_value_law (e : Fin (k+1) → ℝ) (N : ℕ) [NeZero N] (w : Paths C) (j : ℕ) :
    (digitMeasure (windowProb C τ hτ N w j)).map (windowValue C τ hτ e N w j)=
      projectedLaw C τ hτ e (windowStart C τ hτ N w j 0) := by
  let T := step C τ hτ.le
  let b := Real.exp (-τ)
  let p := realProb C τ
  let d := realDigit C τ e
  rw [projectedLaw,blocked_law T d p N (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)) (realDigit_bound C τ e)]
  apply congrArg (ruleLaw (b^N) (blockD T d N b) (blockP T p N))
  funext i
  change (T^[N])^[j+i] w=(T^[N])^[i] ((T^[N])^[j+0] w)
  simpa only [Nat.add_zero,Nat.add_comm j i] using (Function.iterate_add_apply (T^[N]) i j w)

theorem split_window (N : ℕ) [NeZero N] (w : Paths C) (j len : ℕ) {A : Set (Fin (k+1) → ℝ)} {c mass : ℝ}
    (good : PhysicalWindow C τ hτ N w j len A c mass) {e : Fin (k+1) → ℝ} (he : e∈A)
    (geo : ∀ i,SwapGeometry (C i).sys n) :
    ∃ ν ξ : Measure ℝ,
      (allTablesLaw C).map (projectedThick C (windowStart C τ hτ N w j 0) e)=ν+ξ ∧
      ξ.real univ ≤ Real.exp (-c*len) ∧
      ∀ y : ℝ,ν.real {x | |x-y| ≤ (Real.exp (-τ)^N)^len} ≤ mass := by
  obtain ⟨G,mG,small,win⟩ := good
  let p := digitMeasure (windowProb C τ hτ N w j)
  let f := windowValue C τ hτ e N w j
  have mf : Measurable f := measurable_windowValue C τ hτ e N w j
  refine ⟨(p.restrict G).map f,(p.restrict Gᶜ).map f,?_,?_,?_⟩
  · rw [original_thick_law C τ hτ _ geo,← window_value_law C τ hτ e N w j]
    change p.map f=_
    rw [← Measure.map_add _ _ mf,Measure.restrict_add_restrict_compl mG]
  · simpa only [measureReal_def,Measure.map_apply mf MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ] using small
  · intro y
    let E := {x : ℝ | |x-y| ≤ (Real.exp (-τ)^N)^len}
    have mE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
    change ((p.restrict G).map f).real E ≤ _
    rw [measureReal_def,Measure.map_apply mf mE,Measure.restrict_apply (mf mE)]
    exact win e he y

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.window_value_law
#print axioms BanajiYu.Chart.split_window
