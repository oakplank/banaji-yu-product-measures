import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! One physical window serves a fixed, consecutive block of output
dyadic bands. The integer block length is chosen once per chart. -/
namespace BanajiYu.Signed.Bands
open Real
noncomputable section

def dyadicBlock (d : ℝ) := ⌊12*d/Real.log 2⌋₊+1

theorem dyadicBlock_bounds {d : ℝ} (hd : 0<d) :
    0<dyadicBlock d ∧ 12*d≤(dyadicBlock d:ℝ)*Real.log 2 ∧ (dyadicBlock d:ℝ)*Real.log 2≤12*d+Real.log 2 := by
  let b := Real.log 2
  have bp : 0<b := Real.log_pos (by norm_num)
  have lo := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one (12*d/b))
  have hi := (le_div_iff₀ bp).mp (Nat.floor_le (div_nonneg (show 0≤12*d by positivity) bp.le))
  refine ⟨Nat.succ_pos _,?_,?_⟩ <;> simp only [dyadicBlock,Nat.cast_add,Nat.cast_one]
  · exact lo.le
  · change (↑⌊12*d/b⌋₊+1)*b≤12*d+b
    linarith

def physicalHeight (d : ℝ) (m : ℕ) := Real.exp (-(8*d*m))
def middleStart (d : ℝ) (m : ℕ) := Real.exp (3*d*m)
def windowTop (d : ℝ) (m : ℕ) := Real.exp (5*d*m)
def outputBand (d : ℝ) (m l : ℕ) := (2:ℝ)^(dyadicBlock d*m+l)
def normalizedBand (d : ℝ) (m l : ℕ) := outputBand d m l*physicalHeight d m

theorem output_exp (d : ℝ) (m l : ℕ) :
    outputBand d m l=Real.exp ((((dyadicBlock d:ℝ)*m)+l)*Real.log 2) := by
  calc
    _ = (Real.exp (Real.log 2))^(dyadicBlock d*m+l) := by rw [Real.exp_log (by norm_num : (0:ℝ)<2)]; rfl
    _ = _ := by rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_mul]

theorem normalized_exp (d : ℝ) (m l : ℕ) :
    normalizedBand d m l=Real.exp ((((dyadicBlock d:ℝ)*Real.log 2-8*d)*m)+l*Real.log 2) := by
  rw [normalizedBand,output_exp,physicalHeight,← Real.exp_add]
  congr 1
  ring

theorem physical_schedule {d : ℝ} (hd : 2*Real.log 2≤d) (m l : ℕ) (hl : l<dyadicBlock d) :
    1≤normalizedBand d m l ∧
    middleStart d m/normalizedBand d m l≤Real.exp (-d*m) ∧
    normalizedBand d m l/windowTop d m≤Real.exp ((dyadicBlock d:ℝ)*Real.log 2)*Real.exp (-(d/2)*m) ∧
    outputBand d m l*physicalHeight d m^2≤Real.exp ((dyadicBlock d:ℝ)*Real.log 2)*Real.exp (-(3*d)*m) := by
  have bp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have dp : 0<d := by linarith
  obtain ⟨_,lo,hi⟩ := dyadicBlock_bounds dp
  have hll : (l:ℝ)*Real.log 2≤(dyadicBlock d:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) bp.le
  have a := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg m)
  have b := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg m)
  have c := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)
  have pos := mul_nonneg dp.le (Nat.cast_nonneg m)
  have nonneg := mul_nonneg (Nat.cast_nonneg l) bp.le
  rw [normalized_exp,middleStart,windowTop,← Real.exp_sub,← Real.exp_sub,← Real.exp_add,output_exp,
    physicalHeight,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
  simp only [Real.exp_le_exp]
  constructor
  · nlinarith only [a,pos,nonneg]
  constructor
  · nlinarith only [a,nonneg]
  constructor
  · nlinarith only [b,c,hll]
  · norm_num
    nlinarith only [b,c,hll,pos]

theorem chart_frequency_scale {τ : ℝ} (N m : ℕ) :
    windowTop (τ*N) m*(Real.exp (-τ)^N)^(5*m)=1 := by
  rw [windowTop,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  rw [show 5*(τ*N)*m+(5*m)*(N*(-τ))=0 by ring,Real.exp_zero]

end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.physical_schedule
#print axioms BanajiYu.Signed.Bands.chart_frequency_scale
