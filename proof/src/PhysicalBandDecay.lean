import ThreeBandTransfer
import DyadicPhysicalSchedule

/-! Choose the thickness exponent after the sparse-peak exponent.
All three frequency contributions then decay on every dyadic band. -/
namespace BanajiYu.Signed.Bands
open Real
noncomputable section

def rateLoss (θ : ℝ) := min (1/10:ℝ) θ
def retainedRate (θ : ℝ) := 1-rateLoss θ
def decayRate (θ : ℝ) := min (1/2:ℝ) (5*θ)

theorem retainedRate_bounds {θ : ℝ} (hp : 0<θ) : 0≤retainedRate θ ∧ retainedRate θ<1 ∧ 0<decayRate θ := by
  have h : 0<rateLoss θ := lt_min (by norm_num) hp
  have le : rateLoss θ≤1/10 := min_le_left .. 
  refine ⟨by dsimp [retainedRate]; linarith,by dsimp [retainedRate]; linarith,lt_min (by norm_num) (by positivity)⟩

theorem cost_from_ratios {U V T v x K θ : ℝ} (hu : 0<U) (hv : 0<V) (ht : 0<T) (hx : 0≤x) (_hk : 0≤K)
    (low : V/U≤Real.exp (-x)) (high : U/T≤K*Real.exp (-x/2)) (peak : v=Real.exp (-(5*θ)*x))
    (top : T=Real.exp (5*x)) :
    bandCost U V T v (2*Real.exp (-(5*retainedRate θ)*x))≤
      (2*energyConstant*(1+4+36*K^2))*Real.exp (-(decayRate θ)*x) := by
  let ε := rateLoss θ
  let γ := decayRate θ
  let g := Real.exp (5*ε*x)
  have emax : ε≤1/10 := min_le_left ..
  have eθ : ε≤θ := min_le_right ..
  have gmax : γ≤1/2 := min_le_left ..
  have gθ : γ≤5*θ := min_le_right ..
  have grow : energyConstant*T*(2*Real.exp (-(5*retainedRate θ)*x))=2*energyConstant*g := by
    rw [top,show energyConstant*Real.exp (5*x)*(2*Real.exp (-(5*retainedRate θ)*x))=
      2*energyConstant*(Real.exp (5*x)*Real.exp (-(5*retainedRate θ)*x)) by ring,← Real.exp_add]
    congr 2
    dsimp [retainedRate,ε]; ring
  have lo : (V/U)^4≤Real.exp (-4*x) := (pow_le_pow_left₀ (div_nonneg hv.le hu.le) low 4).trans_eq (by
    rw [← Real.exp_nat_mul]; norm_num)
  have hi : (U/T)^2≤K^2*Real.exp (-x) := (pow_le_pow_left₀ (div_nonneg hu.le ht.le) high 2).trans_eq (by
    rw [mul_pow,← Real.exp_nat_mul]; congr 2; norm_num; ring)
  have vp : v^2=Real.exp (-(10*θ)*x) := by rw [peak,← Real.exp_nat_mul]; congr 1; norm_num; ring
  have reduced {z : ℝ} (h : z+5*ε≤ -γ) : Real.exp (z*x)*g≤Real.exp (-γ*x) := by
    rw [show g=Real.exp (5*ε*x) from rfl,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right h hx])
  have ll := reduced (z := -4) (by linarith)
  have mm := reduced (z := -(10*θ)) (by linarith)
  have hh := reduced (z := -1) (by linarith)
  rw [bandCost,grow,vp]
  have gp : 0≤g := (Real.exp_pos _).le
  have ep := energyConstant_pos
  calc
    _ ≤ (Real.exp (-4*x)+4*Real.exp (-(10*θ)*x)+36*(K^2*Real.exp (-x)))*(2*energyConstant*g) := by gcongr
    _ = 2*energyConstant*(Real.exp (-4*x)*g+4*(Real.exp (-(10*θ)*x)*g)+36*K^2*(Real.exp (-1*x)*g)) := by
      rw [neg_one_mul]; ring
    _ ≤ 2*energyConstant*(Real.exp (-γ*x)+4*Real.exp (-γ*x)+36*K^2*Real.exp (-γ*x)) := by gcongr
    _ = _ := by dsimp [γ]; ring

theorem physical_band_decay {d θ : ℝ} (hd : 2*Real.log 2≤d) (m l : ℕ) (hl : l<dyadicBlock d) :
    let U := normalizedBand d m l
    let V := middleStart d m
    let T := windowTop d m
    let K := Real.exp ((dyadicBlock d:ℝ)*Real.log 2)
    bandCost U V T (T^(-θ)) (2*Real.exp (-(5*retainedRate θ)*(d*m)))≤
      (2*energyConstant*(1+4+36*K^2))*Real.exp (-(decayRate θ)*(d*m)) := by
  have dp : 0<d := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  obtain ⟨up,low,hi,_⟩ := physical_schedule hd m l hl
  apply cost_from_ratios (U := normalizedBand d m l) (V := middleStart d m) (T := windowTop d m)
    (K := Real.exp ((dyadicBlock d:ℝ)*Real.log 2)) (x := d*m) (θ := θ)
    (zero_lt_one.trans_le up) (Real.exp_pos _) (Real.exp_pos _) (by positivity) (Real.exp_pos _).le
  · simpa only [neg_mul] using low
  · refine hi.trans_eq ?_
    congr 2
    ring
  · rw [windowTop,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]; congr 1; ring
  · change Real.exp (5*d*m)=Real.exp (5*(d*m)); congr 1; ring
end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.retainedRate_bounds
#print axioms BanajiYu.Signed.Bands.physical_band_decay
