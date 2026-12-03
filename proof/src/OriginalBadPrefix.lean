import PrivateBoxSample
import LocalCoefficients
import TwoSwapPrefixMass

/-! Bound the weight of actual private prefixes with two exceptional swap frequencies. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Coding Thin Bands Chart Peaks Continue45
open scoped ENNReal BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C) (N j : ℕ)

abbrev cutSwap (i : Fin (k+1)) := binaryLaw (amplitudes (C i).sys (cutState C τ hτ P N j i).rule)
abbrev badPrefixes (a b : Fin (k+1) → ℝ) (i z : Fin (k+1)) (V T v : ℝ) :=
  bothPeaks (keptPrefix C τ P N j a b) (fun u => cutCoeff C τ hτ P N j u i)
    (fun u => cutCoeff C τ hτ P N j u z) (cutSwap C τ hτ P N j i) (cutSwap C τ hτ P N j z) V T v

def prefixRadius (K l D W Z : ℝ) :=
  D/(1/K^2)*(2*((K^2*D/l)*W+Z)/(K⁻¹/D)+K^2*(K^2/l+D*K^2/l^2))+1

theorem original_bad_prefix (geo : ∀ i,SwapGeometry (C i).sys n) {i z : Fin (k+1)} (ne : i≠z)
    (a b : Fin (k+1) → ℝ) {l D W Z V T v s Kf : ℝ} (lp : 0<l) (dp : 0<D) (wp : 0≤W) (zp : 0≤Z) (vp : 0<V)
    (inside : ∀ y∈rectangle a b,∀ i,2*l≤y i ∧ y i≤D-1)
    (small : cutHeight τ N j*coordBudget C^2≤ min l 1) (sc : cutHeight τ N j≤1/V)
    (width : W≤((coordBudget C)⁻¹/D)*V/2)
    (F G : Finset ℝ)
    (first : ∀ t,|t|≤(coordBudget C/l)*T → v<‖charFun (cutSwap C τ hτ P N j i) t‖ → ∃ x∈F,|t-x|≤W)
    (second : ∀ t,|t|≤(coordBudget C/l)*T → v<‖charFun (cutSwap C τ hτ P N j z) t‖ → ∃ x∈G,|t-x|≤Z)
    (frost : ∀ t h,0<h → conditional (C i).sys (C i).q n (P i).rule (Metric.ball t h)≤ENNReal.ofReal (Kf*h^s)) :
    cutPrefix C τ P N j (badPrefixes C τ hτ P N j a b i z V T v)≤
      ENNReal.ofReal ((F.card:ℝ)*G.card*Kf*(prefixRadius (coordBudget C) l D W Z/V)^s) := by
  let K := coordBudget C
  let g := macroMultiplier C τ hτ P N j
  let H := cutHeight τ N j
  have kp : 0<K := zero_lt_one.trans_le (coordBudget_one C)
  have mag := multiplier_budget C τ hτ P N j
  have mag0 (w) : g w≠0 := abs_pos.mp ((inv_pos.mpr kp).trans_le (mag w).1)
  have ratio := coeff_ratio_both kp (mag i).1 (mag i).2 (mag z).1 (mag z).2
  have ip : 0<1/K^2 := by positivity
  have cp : 0<K⁻¹/D := by positivity
  have bound (u) (inc : u∈keptPrefix C τ P N j a b) (w : Fin (k+1)) :
      l≤center C τ P N j u w ∧ center C τ P N j u w≤D := by
    obtain ⟨h1,h2⟩ := inside _ inc w
    constructor <;> linarith
  apply two_swap_prefix_mass C (pathStreams C P) (rawCuts C τ P N j) geo ne
    (keptPrefix C τ P N j a b) (fun u => cutCoeff C τ hτ P N j u i) (fun u => cutCoeff C τ hτ P N j u z)
    (cutSwap C τ hτ P N j i) (cutSwap C τ hτ P N j z) F G ip ratio.1 dp.le (by positivity : 0≤K^2*D/l)
    wp zp cp (by positivity : 0≤K^2*(K^2/l+D*K^2/l^2)) vp width _ first second _ frost
  · intro u inc
    let y := center C τ P N j u
    have magnitude (w) := coeff_bounds kp lp (bound u inc w).1 (bound u inc w).2 (mag w).1 (mag w).2
    have yp (w) : 0<y w := lp.trans_le (bound u inc w).1
    simp only [cutCoeff,coeff_at_center]
    refine ⟨(magnitude i).1,(magnitude i).2,(magnitude z).2,?_⟩
    rw [coeff_ratio (mag0 i) (yp i).ne' (yp z).ne']
    apply (positive_ratio_bound lp (bound u inc z).1 (yp i).le (bound u inc i).2).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ratio.2 dp.le) lp.le
  · rw [macro_shifted C τ hτ P N j]
    filter_upwards [cut_close C τ hτ P N j geo] with w hw inc
    let y := center C τ P N j w.1
    let x := cutLift C τ P N j w
    have near := coordinates_near_center lp small (inside _ inc) hw
    have xp (u) : 0<x u := lp.trans_le (near.1 u).1
    have yp (u) : 0<y u := lp.trans_le (near.2 u).1
    have cap (u) : |x u|≤D := by rw [abs_of_pos (xp u)]; exact (near.1 u).2
    refine ⟨(xp z).ne',cap z,?_⟩
    simp only [cutCoeff,coeff_at_center]
    change |(g z/y z)/(g i/y i)-(g z/g i)*x i/x z|≤_
    rw [coeff_ratio (h := g z) (mag0 i) (yp i).ne' (yp z).ne']
    exact ratio_placement kp lp dp.le (Real.exp_pos _).le vp ratio.2 sc (near.1 z).1 (near.2 z).1 (cap i)
      (by rw [abs_sub_comm]; exact hw i) (by rw [abs_sub_comm]; exact hw z)

theorem outside_peak {a b : Fin (k+1) → ℝ} {i z : Fin (k+1)} {V T v : ℝ} {u : addresses C τ P N j}
    (inc : u∈keptPrefix C τ P N j a b) (ok : u∉badPrefixes C τ hτ P N j a b i z V T v) :
    ∀ t∈frequencyAnnulus V T,∃ w,‖charFun (cutSwap C τ hτ P N j w) (cutCoeff C τ hτ P N j u w*t)‖≤v := by
  intro t ht
  by_contra! no
  exact ok ⟨inc,t,ht,no i,no z⟩

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.original_bad_prefix
#print axioms BanajiYu.Signed.RealClock.outside_peak
