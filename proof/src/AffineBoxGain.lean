import PhysicalBoxTools
import AffineWindowBands

/-! Bound the change of a true box-smoothed affine law, with the
discarded probability added at its own mass. -/
namespace BanajiYu.Signed.Bands
open Set MeasureTheory ProbabilityTheory Continue45
open scoped ENNReal Convolution
noncomputable section

theorem convolved_mass_le (η : Measure ℝ) [IsFiniteMeasure η] {r : ℝ} (rp : 0<r) (E : Set ℝ) :
    (η ∗ centeredBox r).real E≤η.real univ := by
  let pr := centeredBox_probability rp
  apply (measureReal_mono (μ := η ∗ centeredBox r) (Set.subset_univ E)).trans_eq
  rw [Measure.conv,map_measureReal_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measureReal_def,
    show (Set.univ : Set (ℝ × ℝ))=Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,Measure.prod_prod,measure_univ (μ := centeredBox r),mul_one]
  rfl

theorem affine_box_gain (μ G ξ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure G] {a loss H Q r : ℝ}
    (ap : 0≤a) (am : a≤1) (split : μ=ENNReal.ofReal a • G+ξ) (lost : ξ.real univ≤loss) (ac : G≪μ)
    (hH : 0≤H) (support : ∀ᵐ x ∂μ,|x|≤H) (rp : 0<r) (small : r≤1) (qp : 0≤Q)
    (energy : (∫⁻ t,ENNReal.ofReal (‖charFun G t‖^2*(boxMultiplier (r*t))^2))≤ENNReal.ofReal Q)
    {E : Set ℝ} (mE : MeasurableSet E) :
    |(μ ∗ centeredBox r).real E-(μ ∗ centeredBox (r/2)).real E|≤Real.sqrt ((2*(H+1))*((1/(2*Real.pi))*Q))+loss := by
  have xi : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ (by
    rw [split]
    exact Measure.le_iff.mpr (fun E _ => by rw [Measure.add_apply]; exact le_add_self))
  let W := Real.sqrt ((2*(H+1))*((1/(2*Real.pi))*Q))
  have bound := box_set_difference G hH (ac.ae_le support) rp small qp energy mE
  have root : |(G ∗ centeredBox r).real E-(G ∗ centeredBox (r/2)).real E|≤W := by
    have h := Real.sqrt_le_sqrt bound
    simpa only [Real.sqrt_sq_eq_abs,abs_abs] using h
  have sum (u : ℝ) (up : 0<u) : (μ ∗ centeredBox u).real E=a*(G ∗ centeredBox u).real E+(ξ ∗ centeredBox u).real E := by
    let pr := centeredBox_probability up
    have finite : (ENNReal.ofReal a • (G ∗ centeredBox u)) E≠∞ := by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [split,Measure.add_conv,Measure.conv_smul_left,measureReal_add_apply finite (measure_ne_top _ _),
      measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal ap]
  have dx : |(ξ ∗ centeredBox r).real E-(ξ ∗ centeredBox (r/2)).real E|≤loss := by
    have big := (convolved_mass_le ξ rp E).trans lost
    have lil := (convolved_mass_le ξ (half_pos rp) E).trans lost
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := ξ ∗ centeredBox r) (s := E)],
      by linarith [measureReal_nonneg (μ := ξ ∗ centeredBox (r/2)) (s := E)]⟩
  rw [sum _ rp,sum _ (half_pos rp),show a*(G ∗ centeredBox r).real E+(ξ ∗ centeredBox r).real E-
    (a*(G ∗ centeredBox (r/2)).real E+(ξ ∗ centeredBox (r/2)).real E)=
    a*((G ∗ centeredBox r).real E-(G ∗ centeredBox (r/2)).real E)+((ξ ∗ centeredBox r).real E-(ξ ∗ centeredBox (r/2)).real E) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ap]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) am).trans root) dx

theorem local_tangent_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → ℝ) (mf : Measurable f) (mg : Measurable g) (Z : Measure ℝ) [IsProbabilityMeasure Z]
    {a h u err gain : ℝ} (hp : 0<h) (up : 0<u) (er : 0≤err)
    (close : ∀ᵐ x ∂P,|f x-g x|≤err) (tangent : P.map g=Z.map (fun x => h*x+a))
    (affine : ∀ E,MeasurableSet E → |(Z ∗ centeredBox u).real E-(Z ∗ centeredBox (u/2)).real E|≤gain)
    {S : Set ℝ} (mS : MeasurableSet S) :
    (P.map f ∗ centeredBox (h*u/2)).real S ≤ (P.map f ∗ centeredBox (h*u)).real S+gain+3*err/(2*(h*u)) := by
  let T := (fun x : ℝ => h*x+a) ⁻¹' S
  have mt : Measurable (fun x : ℝ => h*x+a) := by fun_prop
  have scale (r : ℝ) (rp : 0<r) : (P.map g ∗ centeredBox (h*r)).real S=(Z ∗ centeredBox r).real T := by
    rw [tangent,affine_box_rescale Z hp rp,map_measureReal_apply mt mS]
  have big := coupled_box_mass P f g mf mg (mul_pos hp up) er close mS
  have lil := coupled_box_mass P f g mf mg (half_pos (mul_pos hp up)) er close mS
  rw [scale _ up] at big
  rw [show h*u/2=h*(u/2) by ring,scale _ (half_pos up)] at lil
  have cost : err/(2*(h*u))+err/(2*(h*(u/2)))=3*err/(2*(h*u)) := by field_simp; ring
  rw [show h*u/2=h*(u/2) by ring]
  linarith only [(abs_le.mp big).1,(abs_le.mp lil).2,(abs_le.mp (affine T (mt mS))).1,cost]

end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.affine_box_gain
#print axioms BanajiYu.Signed.Bands.local_tangent_step
