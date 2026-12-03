import OriginalPathDensity
import IndependentInputMixture
import ActiveFactors

/-! Absolute continuity for the original independent product of positive self-similar real variables. -/
namespace BanajiYu
open Set Finset Filter MeasureTheory ProbabilityTheory Signed Signed.Coding Signed.RealClock Signed.Bands Signed.Peaks Signed.Thin
open scoped ENNReal NNReal BigOperators
noncomputable section

theorem active_product_density {k : ℕ} (μ : Fin (k+2) → Measure ℝ) (law : ∀ i,SelfSimilarLaw (μ i))
    (pos : ∀ i,(μ i).support⊆Ioi 0) (active : ∀ i,0<lowerCorrelationDimension (μ i))
    (super : 1<∑ i,lowerCorrelationDimension (μ i)) : productLaw μ≪volume := by
  let A := fun i => Classical.choice (present (law i))
  let inst (i) : IsProbabilityMeasure (μ i) := (law i).1
  let i : Fin (k+2) := ⟨0,by omega⟩
  let z : Fin (k+2) := ⟨1,by omega⟩
  have ne : i≠z := by intro h; have f := congrArg Fin.val h; change (0:ℕ)=1 at f; omega
  obtain ⟨n,win,marks,peaks⟩ := ((original_gradient_windows A active super).and ((actual_thin_coordinates A active).and (actual_peaks A active))).exists
  let C := coordinates A n
  let p := weights A n
  let P := stationaryPaths C p
  obtain ⟨τ,hτ,ψ,Q,_,_,mark,_,mix,gradient⟩ := win
  let G := fun a => Classical.choice (marks.1 a)
  have tm := Measure.ae_ae_of_ae_comp (κ := Q) (μ := P.map ψ) (mix.symm ▸ marks.2)
  have peakcomp : ∀ᵐ w ∂Q ∘ₘ P.map ψ,∀ a,PhysicalPeaks (C a).sys (w a).rule := by
    rw [show Q ∘ₘ P.map ψ=P from mix]
    exact peaks
  have pm := Measure.ae_ae_of_ae_comp (κ := Q) (μ := P.map ψ) peakcomp
  apply original_product_of_log_null μ pos
  intro E mE null
  apply stationary_null_lift C p μ G (fun a => (A a).symbols_stationary) (P.map ψ) Q mix (measurable_positiveLogTest mE)
  filter_upwards [gradient,tm,pm] with y yg yt yp
  filter_upwards [yg,yt,yp] with w gw tw pw
  have nz (a) : initialScale (w a)≠0 := by
    apply mul_ne_zero _ (Real.exp_pos _).ne'
    exact abs_pos.mp (by rw [RealClock.sign_abs]; norm_num)
  exact path_positive_log_null C τ hτ w G ne pw tw (gw (fun a => initialScale (w a)) nz) mE null

/-- Banaji–Yu Conjecture 4.6, including all inactive positive coordinates. -/
theorem conjecture46_proved : BanajiYu.Conjecture46 := by
  apply conjecture46_iff_active.mpr
  intro n μ law pos active super
  have bound : (∑ i,lowerCorrelationDimension (μ i))≤(n:ℝ) := by
    calc _ ≤ ∑ _ : Fin n,(1:ℝ) := sum_le_sum fun i _ => correlation_dimension_le_one (μ i)
         _ = _ := by simp
  have two : (1:ℕ)<n := by exact_mod_cast super.trans_le bound
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  exact active_product_density μ law pos active super

end
end BanajiYu
#check (BanajiYu.conjecture46_proved : BanajiYu.Conjecture46)
#print axioms BanajiYu.active_product_density
#print axioms BanajiYu.conjecture46_proved
