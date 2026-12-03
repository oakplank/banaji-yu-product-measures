import LocalCoefficients
import PrivateBoxSample

/-! The actual positive logarithmic map and its normalized physical tangent are compared on the same tails. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Coding Thin Bands Chart Continue45
open scoped ENNReal BigOperators Convolution
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C) (N j : ℕ)

def linearBound (k : ℕ) (K l : ℝ) := ((k+1:ℕ):ℝ)*(K^2/l)
def tangentError (k : ℕ) (H K l : ℝ) := ((k+1:ℕ):ℝ)*((H*K^2)^2/l^2)
def boxGain (B Q loss : ℝ) := Real.sqrt ((2*(B+1))*((1/(2*Real.pi))*Q))+loss

theorem cut_linear_support (geo : ∀ i,SwapGeometry (C i).sys n) (v : addresses C τ P N j)
    {l D : ℝ} (lp : 0<l) (inc : ∀ i,l≤center C τ P N j v i ∧ center C τ P N j v i≤D) :
    let Q := cutState C τ hτ P N j
    let e := slopeAt C τ P N j v
    let μ := (cutTail C τ hτ P N j).map (linearTail C Q e)
    ∀ᵐ x ∂μ,|x|≤linearBound k (coordBudget C) l := by
  let Q := cutState C τ hτ P N j
  let e := slopeAt C τ P N j v
  let K := coordBudget C
  have kp : 0<K := zero_lt_one.trans_le (coordBudget_one C)
  apply (ae_map_iff (measurable_linearTail C Q e).aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [all_tail_hulls C Q geo] with x hx
  apply (abs_sum_le_sum_abs ..).trans
  have one (i : Fin (k+1)) : |levelCoeff C Q e i*x i|≤K^2/l := by
    have cap := (coord_budgets C i).2
    have a := hx i
    have h : |x i|≤K := abs_le.mpr ⟨by linarith [a.1,neg_abs_le (C i).sys.lo,abs_nonneg (C i).sys.hi],
      by linarith [a.2,le_abs_self (C i).sys.hi,abs_nonneg (C i).sys.lo]⟩
    have mag := multiplier_budget C τ hτ P N j i
    rw [abs_mul,show levelCoeff C Q e i=_ from coeff_at_center C τ hτ P N j v i]
    exact (mul_le_mul (coeff_bounds kp lp (inc i).1 (inc i).2 mag.1 mag.2).2 h (abs_nonneg _) (div_nonneg kp.le lp.le)).trans_eq (by ring)
  exact (sum_le_sum (fun i _ => one i)).trans_eq (by simp [linearBound,nsmul_eq_mul,K])

theorem nonlinear_prefix_gain [NeZero N] (geo : ∀ i,SwapGeometry (C i).sys n) (v : addresses C τ P N j)
    {l D U V T threshold cost c M : ℝ} (lp : 0<l) (inc : ∀ i,2*l≤center C τ P N j v i ∧ center C τ P N j v i≤D-1)
    (small : cutHeight τ N j*coordBudget C^2≤ min l 1) (len : ℕ)
    (A : Set (Fin (k+1) → ℝ)) (slope : slopeAt C τ P N j v∈A) (win : PhysicalWindow C τ hτ N P j len A c M)
    (mp : 0≤M) (half : Real.exp (-c*len)≤1/2) (u1 : 1≤U) (vp : 0<V) (vt : V≤T)
    (scale : 1/2≤T*(Real.exp (-τ)^N)^len) (cp : 0≤cost) (budget : bandCost U V T threshold (2*M)≤cost)
    (hit : ∀ t∈frequencyAnnulus V T,∃ i,‖charFun (binaryLaw (amplitudes (C i).sys (cutState C τ hτ P N j i).rule))
      (cutCoeff C τ hτ P N j v i*t)‖≤threshold)
    {E : Set ℝ} (mE : MeasurableSet E) :
    let H := cutHeight τ N j
    let K := coordBudget C
    let r := H*U⁻¹
    let η := (cutTail C τ hτ P N j).map (fun x => sumLog (place C τ P N j v x))
    (η ∗ centeredBox (r/2)).real E≤(η ∗ centeredBox r).real E+
      boxGain (linearBound k K l) cost (Real.exp (-c*len))+3*tangentError k H K l/(2*r) := by
  let Q := cutState C τ hτ P N j
  let e := slopeAt C τ P N j v
  let q := cutTail C τ hτ P N j
  let L := linearTail C Q e
  let μ := q.map L
  let H := cutHeight τ N j
  let K := coordBudget C
  let y := center C τ P N j v
  let a := sumLog y-H*L (lowerPoint C)
  let X := place C τ P N j v
  let f := fun x => sumLog (X x)
  let g := fun x => logTangent y (X x)
  let cost₀ := boxGain (linearBound k K l) cost (Real.exp (-c*len))
  have fl := measurable_linearTail C Q e
  have prob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff fl.aemeasurable).mpr inferInstance
  have mx : Measurable X := (cut_sample C τ hτ P N j geo).measurable.comp
    (show Measurable (fun x : Fin (k+1) → ℝ => (v,x)) from measurable_const.prodMk measurable_id)
  have mf : Measurable f := measurable_sumLog.comp mx
  have eq (x) : g x=H*L x+a := tangent_rescale C τ hτ P N j v x
  have ms : Measurable (fun z : ℝ => H*z+a) := by fun_prop
  have mg : Measurable g := (funext eq) ▸ ms.comp fl
  have split := affine_window_bands C P e τ hτ N j len mp half win slope geo (zero_lt_one.trans_le u1) vp vt scale hit
  obtain ⟨G,ξ,t,pr,minw,maxw,decomp,loss,ac,energy⟩ := split
  have low (i) : l≤y i ∧ y i≤D := by obtain ⟨b,h⟩ := inc i; constructor <;> linarith
  have support := cut_linear_support C τ hτ P N j geo v lp low
  have hp : 0<H := Real.exp_pos _
  have up := inv_pos.mpr (zero_lt_one.trans_le u1)
  have er : 0≤tangentError k H K l := by dsimp [tangentError]; positivity
  apply local_tangent_step (a := a) (gain := cost₀) q f g mf mg μ hp up er _ _ _ mE
  · filter_upwards [all_tail_hulls C Q geo] with x hx
    have close := place_close C τ hτ P N j v x hx
    have near := coordinates_near_center lp small inc close
    change |sumLog (X x)-logTangent y (X x)|≤tangentError k H K l
    simpa only [tangentError,Fintype.card_fin] using sum_log_remainder (X x) y lp (fun i => (near.1 i).1) (fun i => (near.2 i).1) close
  · rw [show g=(fun z : ℝ => H*z+a) ∘ L from funext eq,show μ=q.map L from rfl,Measure.map_map ms fl]
  · intro B mB
    apply affine_box_gain μ G ξ (by linarith : 0≤t) maxw decomp loss ac (by dsimp [linearBound]; positivity)
      support up ((inv_le_one₀ (zero_lt_one.trans_le u1)).mpr u1) cp _ mB
    simpa only [div_eq_inv_mul] using energy.trans (ENNReal.ofReal_le_ofReal budget)

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.cut_linear_support
#print axioms BanajiYu.Signed.RealClock.nonlinear_prefix_gain
