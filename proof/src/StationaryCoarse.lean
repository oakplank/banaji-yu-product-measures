import StationaryMean
import OriginalStopEntropy

/-! At the canonical physical stopping depth the coarse prefix observation
has the same limiting rate in probability as the complete scalar law. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]
    (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

theorem coarse_probability {τ M rad : ℝ} (hτ : 0<τ) (hM : 0≤M) (hr : M/(1-Real.exp (-τ)) ≤ rad)
    (hdiam : 1≤2*rad) (hd : ∀ v z,|d v z| ≤ M) (mn : MeasurableLaw (law T d p (Real.exp (-τ))))
    (low : LowerWindows P (law T d p (Real.exp (-τ))) rad) :
    TendstoInMeasure P (fun n w => fineBits (2*rad) τ 0 (fun j => d (T^[j] w)) (fun j => p (T^[j] w)) n/n)
      atTop (fun _ => upperRate P (law T d p (Real.exp (-τ))) rad/Real.log 2) := by
  let b := Real.exp (-τ)
  let α := upperRate P (law T d p b) rad
  let H := fun n ω => meshH (law T d p b ω) rad n
  let C := Real.log 3/Real.log 2
  let g := fun (n : ℕ) ω => C/n+|H n ω-α*n|/((n:ℝ)*Real.log 2)
  have lg := Real.log_pos one_lt_two
  have hb : 0 < b := Real.exp_pos _
  have hlt : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  have c0 : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num)) lg.le
  have ig (n : ℕ) : Integrable (g n) P := (integrable_const _).add
    (((mesh_int (law T d p b) mn (fun w => rule_prob b d p (orbit T w)) rad n).sub (integrable_const (α*n))).abs.div_const _)
  have nn (n : ℕ) (ω) : 0 ≤ g n ω := add_nonneg (div_nonneg c0 (Nat.cast_nonneg n))
    (div_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg n) lg.le))
  apply in_measure_of_mean_bound P _ g _ ig nn
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have mr : 0 < (n:ℝ) := by exact_mod_cast hn
    intro ω
    let ν := law T d p b ω
    let y := fineBits (2*rad) τ 0 (fun j => d (T^[j] ω)) (fun j => p (T^[j] ω)) n
    let x := dyadicBits ν n
    have inst : IsProbabilityMeasure ν := rule_prob b d p (orbit T ω)
    have hν := rule_bounded hb hlt hM hr d p hd (orbit T ω)
    have err : |y-x| ≤ C := coarse_prefix_error hτ (by linarith) hM _ _ (fun j => hd (T^[j] ω)) hr n
    have eq : y/n-α/Real.log 2 = (y-x)/n+(H n ω-α*n)/((n:ℝ)*Real.log 2) := by
      change y/n-α/Real.log 2 = (y-x)/n+(meshH ν rad n-α*n)/((n:ℝ)*Real.log 2)
      rw [meshH_in_bits ν rad hν n]
      dsimp [x]
      field_simp; ring
    change |y/n-α/Real.log 2| ≤ _
    rw [eq]
    apply (abs_add_le ..).trans
    simp only [abs_div,abs_of_pos mr,abs_of_pos (mul_pos mr lg)]
    exact add_le_add (div_le_div_of_nonneg_right err mr.le) le_rfl
  · have absrate := mean_abs (law T d p b) mn (fun w => rule_prob b d p (orbit T w)) (fun w => rule_bounded hb hlt hM hr d p hd (orbit T w)) low
    have lim := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C).add (absrate.div_const (Real.log 2))
    rw [zero_div,add_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have irr : Integrable (fun ω => |H n ω-α*n|/((n:ℝ)*Real.log 2)) P :=
      ((mesh_int (law T d p b) mn (fun w => rule_prob b d p (orbit T w)) rad n).sub (integrable_const (α*n))).abs.div_const _
    change C/n+((∫ ω, |H n ω-α*n| ∂P)/n)/Real.log 2 = ∫ ω, C/n+|H n ω-α*n|/((n:ℝ)*Real.log 2) ∂P
    rw [integral_add (integrable_const (C/n)) irr,integral_div]
    simp only [integral_const,probReal_univ,one_smul,div_div]
    rw [integral_div]

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.coarse_probability
