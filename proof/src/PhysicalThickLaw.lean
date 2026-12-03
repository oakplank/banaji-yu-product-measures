import PhysicalTableRows
import OriginalThickSeries
import OriginalRationalChart

/-! The full scalar law from the sampled physical clock is the projection
of the actual signed thick series after the initial coordinate calibration. -/
namespace BanajiYu.Signed.RealClock
open Finset Filter MeasureTheory ProbabilityTheory Prefix Coding Chart Stationary Thin
open scoped Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C)

def chosenHistory (Z : Tables C) : Histories C P := fun i j => Z i j ((P i).rule j)

theorem tables_realize (Z : Tables C) (m : ℕ) : realizes C P τ
    (originalTuples C τ hτ.le P (m := m) (fun j => tablePicks C τ hτ.le P Z j)) (chosenHistory C P Z) := by
  intro j i a
  let e := finCongr (count_at C τ hτ.le P j i)
  obtain ⟨b,rfl⟩ := e.surjective a
  apply Subtype.ext
  unfold originalTuples
  rw [unpack_value C τ hτ.le P j _ i b]
  exact (congrArg (fun R => (Z i (cuts C P τ i j+b.val) R).val) (rule_at C τ hτ.le P j i b)).symm

include hτ in
theorem cuts_diverge (i : Fin (k+1)) : Tendsto (cuts C P τ i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  obtain ⟨N,hN⟩ := exists_nat_gt (elapsed (P i) r/τ)
  filter_upwards [eventually_ge_atTop N] with m hm
  have e : elapsed (P i) r ≤ (m:ℝ)*τ := ((div_lt_iff₀ hτ).mp hN).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hτ.le)
  by_contra! before
  have contra := (elapsed_mono (P i)).monotone (show cuts C P τ i m+1≤r by omega)
  have latest := (cut_spec (P i) ((m:ℝ)*τ) (mul_nonneg (Nat.cast_nonneg m) hτ.le)).2
  dsimp only [cuts] at contra
  linarith [(P i).age_nonneg]

def projectedThick (e : Fin (k+1) → ℝ) (Z : Tables C) :=
  ∑ i,(sign (P i)*Real.exp (P i).age*rawThick (C i).sys (C i).q n (P i).rule (Z i))*e i

theorem table_projection_value (geo : ∀ i,SwapGeometry (C i).sys n) (e : Fin (k+1) → ℝ) (Z : Tables C) :
    (∑' j,Real.exp (-τ)^j*realDigit C τ e (atStep C τ hτ.le P j) (tablePicks C τ hτ.le P Z j))=projectedThick C P e Z := by
  let b := Real.exp (-τ)
  let z := tablePicks C τ hτ.le P Z
  let f := fun j : ℕ => b^j*realDigit C τ e (atStep C τ hτ.le P j) (z j)
  let M := digitBound C τ*∑ i,|e i|
  have bp : 0<b := Real.exp_pos _
  have bl : b<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  have sf : Summable f := by
    apply ((hasSum_geometric_of_lt_one bp.le bl).summable.mul_right M).of_norm_bounded
    intro j
    change ‖b^j*realDigit C τ e _ (z j)‖ ≤ b^j*M
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg bp.le _)]
    exact mul_le_mul_of_nonneg_left (realDigit_bound C τ e _ _) (pow_nonneg bp.le _)
  have pref (m : ℕ) : (∑ j ∈ range m,f j)=∑ i,oneSum C P τ (chosenHistory C P Z) m i*e i := by
    rw [← Fin.sum_univ_eq_sum_range f]
    change prefixValue b (fun j => realDigit C τ e (atStep C τ hτ.le P j)) m (fun j => z j.val)=_
    rw [projected_value]
    apply sum_congr rfl
    intro i _
    rw [coordinate_value C τ hτ.le P _ _ (tables_realize C τ hτ P Z m)]
  have limit (i : Fin (k+1)) : Tendsto (fun m => oneSum C P τ (chosenHistory C P Z) m i*e i) atTop
      (𝓝 ((sign (P i)*Real.exp (P i).age*rawThick (C i).sys (C i).q n (P i).rule (Z i))*e i)) := by
    have su := summable_weighted (C i).sys n (geo i) (P i).rule (fun R u => thickOffset (S := (C i).sys) R u)
      (fun j => ((Z i j) ((P i).rule j)).val)
    exact (tendsto_const_nhds.mul (su.hasSum.tendsto_sum_nat.comp (cuts_diverge C τ hτ P i))).mul_const _
  change (∑' j,f j)=_
  apply tendsto_nhds_unique sf.hasSum.tendsto_sum_nat
  simpa only [pref,projectedThick] using (tendsto_finsetSum univ (fun i _ => limit i))

theorem original_thick_law (geo : ∀ i,SwapGeometry (C i).sys n) (e : Fin (k+1) → ℝ) :
    (allTablesLaw C).map (projectedThick C P e)=projectedLaw C τ hτ e P := by
  let f := fun (z : (j : ℕ) → Picks C τ (shapeAt C τ hτ.le P j)) =>
    ∑' j,Real.exp (-τ)^j*realDigit C τ e (atStep C τ hτ.le P j) (z j)
  have mf : Measurable f := Measurable.tsum (fun j => measurable_const.mul
    ((measurable_of_finite (realDigit C τ e (atStep C τ hτ.le P j))).comp (measurable_pi_apply j)))
  change _ = (digitMeasure (fun j => shapeLaw C τ (shapeAt C τ hτ.le P j))).map f
  rw [← (tablePicks_law C τ hτ.le P).map_eq,Measure.map_map mf (tablePicks_law C τ hτ.le P).measurable]
  exact congrArg (fun g => (allTablesLaw C).map g) (funext (fun Z => (table_projection_value C τ hτ P geo e Z).symm))

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.table_projection_value
#print axioms BanajiYu.Signed.RealClock.original_thick_law
