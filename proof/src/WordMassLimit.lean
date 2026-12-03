import WordDuration

/-! Pass the almost-sure statement about infinite original words to the actual
finite weighted mass of short prefixes. -/
namespace BanajiYu.Signed.Threshold
open Finset Filter MeasureTheory ProbabilityTheory Prefix
open scoped Topology BigOperators ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : System ι) (p : PMF ι)

def shortMass (n : ℕ) (c : ℝ) := ∑ w ∈ shortWords S n c,(iidWord p n w).toReal

theorem short_mass_limit {c : ℝ} (hc : c < meanLength S p) :
    Tendsto (fun n : ℕ => shortMass S p n c) atTop (𝓝 1) := by
  classical
  let ρ := digitMeasure (fun _ : ℕ => p)
  let F := fun (n : ℕ) (w : ℕ → ι) (i : Fin n) => w i
  let E := fun n => F n ⁻¹' (shortWords S n c : Set (Word ι n))
  have mf (n) : Measurable (F n) := Measurable.of_eval fun i => measurable_pi_apply (i:ℕ)
  have mE (n) : MeasurableSet (E n) := (mf n) (shortWords S n c).measurableSet
  let fn := fun n => (E n).indicator (fun _ : ℕ → ι => (1:ℝ))
  have lim : ∀ᵐ w ∂ρ,Tendsto (fun n => fn n w) atTop (𝓝 1) := by
    filter_upwards [eventually_short S p hc] with w hw
    apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    filter_upwards [hw] with n hn
    exact (Set.indicator_of_mem (show w ∈ E n from hn) (fun _ : ℕ → ι => (1:ℝ))).symm
  have integrals := tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ => (1:ℝ))
    (fun n => (measurable_const.indicator (mE n)).aestronglyMeasurable) (integrable_const (1:ℝ))
    (fun n => Eventually.of_forall (fun w => show ‖fn n w‖ ≤ 1 by
      by_cases hw : w ∈ E n <;> simp [fn,hw])) lim
  have value (n) : (∫ w,fn n w ∂ρ) = shortMass S p n c := by
    rw [show (∫ w,fn n w ∂ρ)=ρ.real (E n) from integral_indicator_one (mE n)]
    change (ρ (F n ⁻¹' (shortWords S n c : Set _))).toReal = _
    rw [← Measure.map_apply (mf n) (shortWords S n c).measurableSet,
      show ρ.map (F n)=(iidWord p n).toMeasure from first_word_measure (fun _ : ℕ => p) n,
      PMF.toMeasure_apply_finset,ENNReal.toReal_sum (fun w _ => (iidWord p n).apply_ne_top w)]
    rfl
  have converged : Tendsto (fun n : ℕ => ∫ w,fn n w ∂ρ) atTop (𝓝 1) := by
    simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using integrals
  exact converged.congr' (Eventually.of_forall value)

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.short_mass_limit
