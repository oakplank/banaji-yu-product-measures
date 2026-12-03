import FourierSmallBall

/-! The true difference law gives the same one-scale interval bound
on every frequency cell. The weights from the Gaussian kernel are summable. -/
namespace BanajiYu.Signed.Bands
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

def cell (R : ℝ) (k : ℤ) := {z : ℝ | |R*z-k| ≤ 1/2}
def cellWeight (k : ℤ) := Real.exp 1*Real.exp (-1)^k.natAbs

theorem cell_measurable (R : ℝ) (k : ℤ) : MeasurableSet (cell R k) := measurableSet_le (by fun_prop) measurable_const

theorem difference_cell (μ : Measure ℝ) [IsProbabilityMeasure μ] {R r M : ℝ} (hR : 0<R) (hr : 1/2 ≤ R*r)
    (window : ∀ y : ℝ,μ {x | |x-y| ≤ r} ≤ ENNReal.ofReal M) (k : ℤ) :
    differenceLaw μ (cell R k) ≤ ENNReal.ofReal M := by
  have mE : MeasurableSet ((fun p : ℝ × ℝ => p.1-p.2) ⁻¹' cell R k) := (measurable_fst.sub measurable_snd) (cell_measurable R k)
  rw [differenceLaw,Measure.map_apply (by fun_prop) (cell_measurable R k),Measure.prod_apply_symm mE]
  calc
    _ ≤ ∫⁻ _y,ENNReal.ofReal M ∂μ := by
      apply lintegral_mono
      intro y
      refine le_trans ?_ (window (y+k/R))
      apply measure_mono
      intro x hx
      change |R*(x-y)-k| ≤ 1/2 at hx
      change |x-(y+k/R)| ≤ r
      have eqn : x-(y+k/R)=(R*(x-y)-k)/R := by field_simp; ring
      rw [eqn,abs_div,abs_of_pos hR,div_le_iff₀ hR]
      linarith
    _ = _ := by simp

theorem summable_cellWeight : Summable cellWeight := by
  have geo := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))).summable
  have all : Summable (fun k : ℤ => Real.exp (-1)^k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simp [geo]
  exact all.mul_left _

theorem cellWeight_pos (k : ℤ) : 0<cellWeight k := mul_pos (Real.exp_pos _) (pow_pos (Real.exp_pos _) _)

theorem gaussian_cell_bound {R z : ℝ} {k : ℤ} (hz : z∈cell R k) : Real.exp (-(R*z)^2/2) ≤ cellWeight k := by
  let t := R*z
  have h : |t-k| ≤ 1/2 := hz
  have norm : |(k:ℝ)| ≤ |t|+1/2 := by
    have tri := abs_sub_le (k:ℝ) t 0
    rw [sub_zero,sub_zero,abs_sub_comm (k:ℝ) t] at tri
    linarith
  have kabs : (k.natAbs:ℝ)=|(k:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have exponent : -(t^2)/2 ≤ 1-(k.natAbs:ℝ) := by
    rw [kabs]
    nlinarith [sq_nonneg (|t|-1),sq_abs t]
  calc
    _ ≤ Real.exp (1-(k.natAbs:ℝ)) := Real.exp_le_exp.mpr exponent
    _ = _ := by rw [cellWeight,← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring

def gaussianCellSum := ∑' k : ℤ,cellWeight k

theorem gaussianCellSum_pos : 0<gaussianCellSum :=
  (cellWeight_pos 0).trans_le (summable_cellWeight.le_tsum 0 (fun i _ => (cellWeight_pos i).le))

theorem gaussian_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {R r M : ℝ} (hR : 0<R) (hr : 1/2≤R*r) (hM : 0≤M)
    (window : ∀ y : ℝ,μ {x | |x-y| ≤ r} ≤ ENNReal.ofReal M) :
    (∫ z,Real.exp (-(R*z)^2/2) ∂differenceLaw μ) ≤ gaussianCellSum*M := by
  let D := differenceLaw μ
  let f := fun z : ℝ => ENNReal.ofReal (Real.exp (-(R*z)^2/2))
  have cover : ⋃ k : ℤ,cell R k=univ := eq_univ_of_forall fun z => mem_iUnion.mpr ⟨round (R*z),abs_sub_round (R*z)⟩
  have one (k : ℤ) : (∫⁻ z in cell R k,f z ∂D) ≤ ENNReal.ofReal (cellWeight k)*ENNReal.ofReal M := by
    calc
      _ ≤ ∫⁻ _z in cell R k,ENNReal.ofReal (cellWeight k) ∂D := setLIntegral_mono' (cell_measurable R k) (fun z hz =>
        ENNReal.ofReal_le_ofReal (gaussian_cell_bound hz))
      _ = _*D (cell R k) := setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right (difference_cell μ hR hr window k) _
  have bound : (∫⁻ z,f z ∂D) ≤ ENNReal.ofReal (gaussianCellSum*M) := by
    calc
      _ = ∫⁻ z in ⋃ k : ℤ,cell R k,f z ∂D := by rw [cover,Measure.restrict_univ]
      _ ≤ ∑' k : ℤ,∫⁻ z in cell R k,f z ∂D := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℤ,ENNReal.ofReal (cellWeight k)*ENNReal.ofReal M := ENNReal.tsum_le_tsum one
      _ = _ := by
        rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun k => (cellWeight_pos k).le) summable_cellWeight,
        ENNReal.ofReal_mul gaussianCellSum_pos.le]
        rfl
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)) (by fun_prop)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal (mul_nonneg gaussianCellSum_pos.le hM))

end
end BanajiYu.Signed.Bands

#print axioms BanajiYu.Signed.Bands.difference_cell
#print axioms BanajiYu.Signed.Bands.gaussian_mass
