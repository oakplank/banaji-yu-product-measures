import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic

/-! Match the ordinary Fourier integral of a compact box-smoothed
density with its L2 Fourier transform. The density can be discontinuous. -/

open MeasureTheory Set Real
open scoped FourierTransform SchwartzMap ComplexInnerProductSpace ENNReal

namespace BanajiYu.Continue45

noncomputable section

private theorem test_toLp {f : ℝ → ℂ} (hf : MemLp f 2) (g : 𝓢(ℝ,ℂ)) :
    inner ℂ (hf.toLp f) (g.toLp 2)=∫ x,inner ℂ (f x) (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,g.coeFn_toLp 2] with x hx gx
  rw [hx,gx]

/-- For an integrable L2 density whose ordinary transform is in L2,
the two Fourier constructions agree. The proof tests on dense Schwartz
functions and only integrates absolutely in the intermediate swap. -/
theorem integral_fourier_toLp {f : ℝ → ℂ} (int : Integrable f) (hf : MemLp f 2)
    (hF : MemLp (𝓕 f) 2) : 𝓕 (hf.toLp f)=hF.toLp (𝓕 f) := by
  apply ext_inner_right ℂ
  intro h
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (by norm_num)
    (μ := volume)).induction_on (p := fun z => inner ℂ (𝓕 (hf.toLp f)) z=inner ℂ (hF.toLp (𝓕 f)) z) h
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro g
  simp only [SchwartzMap.toLpCLM_apply]
  have dual : (∫ x,inner ℂ (𝓕 f x) (g x))=∫ x,inner ℂ (f x) ((𝓕⁻ g) x) := by
    simpa [SchwartzMap.fourierInv_coe] using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ (E := ℂ)) (L := innerₗ ℝ) continuous_fourierChar continuous_inner int g.integrable
  calc
    _ = inner ℂ (𝓕 (hf.toLp f)) (𝓕 ((𝓕⁻ g).toLp 2 volume)) := by
      rw [SchwartzMap.toLp_fourier_eq,FourierTransform.fourier_fourierInv_eq]
    _ = inner ℂ (hf.toLp f) ((𝓕⁻ g).toLp 2 volume) := Lp.inner_fourier_eq _ _
    _ = _ := test_toLp hf _
    _ = _ := dual.symm
    _ = _ := (test_toLp hF _).symm

theorem density_inner_energy (g : ℝ → ℂ) (hg : MemLp g 2) :
    ((∫ x,‖g x‖^2 : ℝ):ℂ)=inner ℂ (hg.toLp g) (hg.toLp g) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow _ _
/-- This is the spatial energy of the actual density, using the ordinary
Fourier integral at every frequency and the Mathlib 2π convention. -/
theorem integral_plancherel {f : ℝ → ℂ} (int : Integrable f) (hf : MemLp f 2)
    (hF : MemLp (𝓕 f) 2) : (∫ x,‖f x‖^2) = ∫ t,‖𝓕 f t‖^2 := by
  apply Complex.ofReal_injective
  rw [density_inner_energy f hf,density_inner_energy _ hF,← integral_fourier_toLp int hf hF,Lp.inner_fourier_eq]

#print axioms integral_fourier_toLp
#print axioms integral_plancherel

end
end BanajiYu.Continue45
