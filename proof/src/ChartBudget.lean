import ChartSchedule
import NonlinearPrefixGain
import DyadicBoxAC

/-! The four local errors are summable along the same sequence of physical windows. -/
namespace BanajiYu.Signed.RealClock
open Set Filter Finset MeasureTheory ProbabilityTheory Bands Chart Continue45
open scoped Topology BigOperators ENNReal Convolution
noncomputable section

def costAt (d θ : ℝ) (m : ℕ) := chartBandConstant d*Real.exp (-(decayRate θ)*(d*m))
def taylorCharge (k : ℕ) (K l d : ℝ) (m : ℕ) :=
  ((3*((k+1:ℕ):ℝ)*K^4/(2*l^2))*Real.exp ((dyadicBlock d:ℝ)*Real.log 2))*Real.exp (-(3*d)*m)
def gainAt (k : ℕ) (K l d θ c : ℝ) (m : ℕ) :=
  boxGain (linearBound k K l) (costAt d θ m) (Real.exp (-c*((5*m:ℕ):ℝ)))+taylorCharge k K l d m
def faceCharge (k : ℕ) (K Kf s d : ℝ) (m : ℕ) :=
  2*(2*((k+1:ℕ):ℝ)*Kf*(2*(physicalHeight d m*K^2))^s)

theorem taylorCharge_le {d K l : ℝ} (k m h : ℕ) (dh : 2*Real.log 2≤d) (bh : h<dyadicBlock d) :
    3*tangentError k (physicalHeight d m) K l/(2*(outputBand d m h)⁻¹)≤taylorCharge k K l d m := by
  let A := 3*((k+1:ℕ):ℝ)*K^4/(2*l^2)
  have ap : 0≤A := by dsimp [A]; positivity
  have ht := (physical_schedule dh m h bh).2.2.2
  calc _ = A*(outputBand d m h*physicalHeight d m^2) := by
         dsimp [tangentError,A]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left ht ap).trans_eq (by dsimp [taylorCharge,A]; ring)

theorem gainAt_nonneg {l : ℝ} (k : ℕ) (K d θ c : ℝ) (m : ℕ) : 0≤gainAt k K l d θ c m := by
  dsimp [gainAt,boxGain,taylorCharge]; positivity

theorem gainAt_summable {l d θ c : ℝ} (k : ℕ) (K : ℝ) (lp : 0<l) (dp : 0<d) (hp : 0<θ) (cp : 0<c) :
    Summable (gainAt k K l d θ c) := by
  let B := linearBound k K l
  let S := (2*(B+1))*((1/(2*Real.pi))*chartBandConstant d)
  let A := (3*((k+1:ℕ):ℝ)*K^4/(2*l^2))*Real.exp ((dyadicBlock d:ℝ)*Real.log 2)
  have bp : 0≤B := by dsimp [B,linearBound]; positivity
  have ch := chartBandConstant_pos d
  have sp : 0≤S := by dsimp [S]; positivity
  have γ := (retainedRate_bounds hp).2.2
  have first := summable_geometric_exp (Real.sqrt S) (show 0<decayRate θ*d/2 by positivity)
  have second := summable_geometric_exp 1 (show 0<5*c by positivity)
  have third := summable_geometric_exp A (show 0<3*d by positivity)
  apply (first.add second |>.add third).congr
  intro m
  change (Real.sqrt S*Real.exp (-(decayRate θ*d/2)*m)+1*Real.exp (-(5*c)*m))+A*Real.exp (-(3*d)*m)=_
  have root : Real.sqrt S*Real.exp (-(decayRate θ*d/2)*m)=Real.sqrt ((2*(B+1))*((1/(2*Real.pi))*costAt d θ m)) := by
    rw [show (2*(B+1))*((1/(2*Real.pi))*costAt d θ m)=S*(Real.exp (-(decayRate θ*d/2)*m))^2 by
      dsimp [S,costAt]; rw [← Real.exp_nat_mul]; norm_num; ring_nf]
    rw [Real.sqrt_mul sp,Real.sqrt_sq (Real.exp_pos _).le]
  rw [root,one_mul]
  change _=Real.sqrt ((2*(B+1))*((1/(2*Real.pi))*costAt d θ m))+Real.exp (-c*((5*m:ℕ):ℝ))+A*Real.exp (-(3*d)*m)
  rw [show -c*((5*m:ℕ):ℝ)= -(5*c)*m by push_cast; ring]

theorem faceCharge_nonneg {Kf : ℝ} (k : ℕ) (K s d : ℝ) (kp : 0≤Kf) (m : ℕ) : 0≤faceCharge k K Kf s d m := by
  dsimp [faceCharge,physicalHeight]; positivity

theorem faceCharge_summable {d s : ℝ} (k : ℕ) (K Kf : ℝ) (dp : 0<d) (sp : 0<s) :
    Summable (faceCharge k K Kf s d) := by
  let A := (2*(2*((k+1:ℕ):ℝ)*Kf))*(2*K^2)^s
  apply (summable_geometric_exp A (show 0<8*d*s by positivity)).congr
  intro m
  have one : (2*(physicalHeight d m*K^2))^s=(2*K^2)^s*Real.exp (-(8*d*s)*m) := by
    rw [show 2*(physicalHeight d m*K^2)=(2*K^2)*physicalHeight d m by ring,
      Real.mul_rpow (by positivity : 0≤2*K^2) (show 0≤physicalHeight d m from (Real.exp_pos _).le),physicalHeight,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 2
    ring
  dsimp only [faceCharge,A]; rw [one]; ring

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.taylorCharge_le
#print axioms BanajiYu.Signed.RealClock.gainAt_summable
#print axioms BanajiYu.Signed.RealClock.faceCharge_summable
