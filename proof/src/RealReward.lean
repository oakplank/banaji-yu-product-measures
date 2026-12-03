import RealObservation

/-! The measured finite-shape entropy counts each original branch reward
once, at retirement. Time averages therefore use the original renewal means. -/
namespace BanajiYu.Signed.RealClock
open Finset MeasureTheory ProbabilityTheory Prefix Filter Stationary
open scoped Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n) (τ : ℝ) (hτ : 0<τ)

def reward (i : Fin k) (R : Rule (Fin (C i).size) n) := Real.log (Fintype.card (Choice (C i).sys (C i).q R))

theorem shape_total (w : Paths C) (m : ℕ) :
    cumulative (fun j => nats (shapeLaw C τ (shapeAt C τ hτ.le w j))) m =
      ∑ i,cumulative (fun r => reward C i ((w i).rule r)) (cuts C w τ i m) := by
  unfold cumulative
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [shape_entropy]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Signed.sum_chunks (cuts C w τ i) (cuts_zero C w τ i) (cuts_mono C w τ hτ.le i) m]
  apply sum_congr rfl
  intro j _
  let e := finCongr (count_at C τ hτ.le w j i)
  apply Fintype.sum_equiv e
  intro a
  exact congrArg (reward C i) (rule_at C τ hτ.le w j i a)

theorem shape_reward_limit (w : Paths C) (L J : Fin k → ℝ) (hL : ∀ i,0<L i)
    (time : ∀ i,Tendsto (fun m : ℕ => elapsed (w i) m/m) atTop (𝓝 (L i)))
    (branch : ∀ i,Tendsto (fun m : ℕ => cumulative (fun r => reward C i ((w i).rule r)) m/m) atTop (𝓝 (J i))) :
    Tendsto (fun m : ℕ => cumulative (fun j => nats (shapeLaw C τ (shapeAt C τ hτ.le w j))) m/m)
      atTop (𝓝 (τ*(∑ i,J i/L i))) := by
  have spec (i : Fin k) (m : ℕ) : elapsed (w i) (cuts C w τ i m) ≤ m*τ+(w i).age ∧
      m*τ+(w i).age < elapsed (w i) (cuts C w τ i m+1) := by
    simpa only [cuts,add_comm (w i).age] using (cut_spec (w i) (m*τ) (mul_nonneg (Nat.cast_nonneg _) hτ.le))
  have per (i) := renewal_reward (cuts C w τ i) (age := (w i).age) hτ (hL i)
    (fun r => roof_pos (C i).sys ((w i).rule r)) (fun r => roof_le_max (C i).sys n ((w i).rule r))
    (spec i) (time i) (branch i)
  simp_rw [shape_total C τ hτ w,sum_div]
  rw [mul_sum]
  exact tendsto_finsetSum univ (fun i _ => per i)

theorem stationary_reward (P : Measure (Paths C)) [IsProbabilityMeasure P] (erg : Ergodic (step C τ hτ.le) P)
    (L J : Fin k → ℝ) (hL : ∀ i,0<L i)
    (time : ∀ᵐ w ∂P,∀ i,Tendsto (fun m : ℕ => elapsed (w i) m/m) atTop (𝓝 (L i)))
    (branch : ∀ᵐ w ∂P,∀ i,Tendsto (fun m : ℕ => cumulative (fun r => reward C i ((w i).rule r)) m/m)
      atTop (𝓝 (J i))) :
    (∫ w,nats (shapeLaw C τ (shape C τ w)) ∂P)/τ = ∑ i,J i/L i := by
  let f := fun w => nats (shapeLaw C τ (shape C τ w))
  have mf : Measurable f := (measurable_of_finite (fun v => nats (shapeLaw C τ v))).comp (measurable_shape C τ)
  have inte : Integrable f P := Integrable.of_bound mf.aestronglyMeasurable
    (∑ v,‖nats (shapeLaw C τ v)‖) (Eventually.of_forall fun w =>
      single_le_sum (fun v _ => norm_nonneg (nats (shapeLaw C τ v))) (mem_univ (shape C τ w)))
  obtain ⟨w,ht,hb,hm⟩ := (time.and (branch.and (FractalGeometry.Ergodic.birkhoff_ergodic erg inte))).exists
  have limit := shape_reward_limit C τ hτ w L J hL ht hb
  have same : ∫ w,f w ∂P = τ*(∑ i,J i/L i) := tendsto_nhds_unique hm (by
    simpa only [f,birkhoffAverage,birkhoffSum,smul_eq_mul,div_eq_inv_mul,cumulative] using limit)
  change (∫ w,f w ∂P)/τ = _
  rw [same,mul_div_cancel_left₀ _ hτ.ne']

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.shape_total
#print axioms BanajiYu.Signed.RealClock.shape_reward_limit
#print axioms BanajiYu.Signed.RealClock.stationary_reward
