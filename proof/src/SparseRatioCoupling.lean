import IndependentFamilies
import Mathlib.Tactic

/-! Cover the simultaneous peaks on the joint address space. A prefix
ratio only approximates the realized ratio. No inverse address map
is needed, including when original maps overlap. -/
namespace BanajiYu.Signed.Peaks
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

-- The center estimate also appears in the separate SparseRatios development.
theorem peak_centers {w p l m R H J L : ℝ} (hR : 0<R) (hH : H≤R/2)
    (hw : |w|≤L) (hp : R≤|p|) (hl : |p-l|≤H) (hm : |w*p-m|≤J) :
    |w-m/l|≤2*(L*H+J)/R := by
  have hL : 0≤L := (abs_nonneg w).trans hw
  have hlo : R/2≤|l| := by
    have tri := abs_sub_le p l 0
    simp only [sub_zero] at tri
    linarith
  have hlp : 0 < |l| := by linarith
  have hn : |w*l-m|≤L*H+J := by
    calc
      _ = |w*(l-p)+(w*p-m)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_sub_comm l p]
        exact add_le_add (mul_le_mul hw hl (abs_nonneg _) hL) hm
  have hnn := (abs_nonneg _).trans hn
  rw [show w-m/l=(w*l-m)/l by field_simp [abs_pos.mp hlp],abs_div,div_le_div_iff₀ hlp hR]
  nlinarith [mul_le_mul_of_nonneg_right hn hR.le,mul_le_mul_of_nonneg_right hlo hnn]

theorem original_ratio_mass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X Y w : Ω → ℝ)
    (joint : MeasurePreserving (fun z => (X z,Y z)) P (μ.prod ν)) (S : Set Ω) (F G : Finset ℝ)
    {a R H J L D err : ℝ} {M : ℝ≥0∞} (ha : a≠0) (hR : 0<R) (hH : H≤R/2)
    (approx : ∀ᵐ z ∂P,z∈S → Y z≠0 ∧ |Y z|≤D ∧ |w z-a*X z/Y z|≤err)
    (peaks : ∀ z∈S,|w z|≤L ∧ ∃ p : ℝ,R≤|p| ∧ (∃ l∈F,|p-l|≤H) ∧ (∃ m∈G,|w z*p-m|≤J))
    (frost : ∀ t : ℝ,μ {x | |x-t|≤(D/|a|)*(2*(L*H+J)/R+err)}≤M) :
    P S≤(F.card:ℝ≥0∞)*G.card*M := by
  let u := 2*(L*H+J)/R
  let B := fun (c : ℝ) => {z : ℝ × ℝ | |z.1-z.2/a*c|≤(D/|a|)*(u+err)}
  let T := fun lm : ℝ × ℝ => (fun z => (X z,Y z)) ⁻¹' B (lm.2/lm.1)
  have meas (c) : MeasurableSet (B c) := measurableSet_le (by fun_prop) measurable_const
  have mass (lm : ℝ × ℝ) : P (T lm)≤M := by
    rw [show P (T lm)=(μ.prod ν) (B (lm.2/lm.1)) from (joint.measure_preimage (meas _).nullMeasurableSet),
      Measure.prod_apply_symm (meas _)]
    exact (lintegral_mono (fun y => frost (y/a*(lm.2/lm.1)))).trans_eq (by simp)
  have subset : S≤ᵐ[P] ⋃ lm∈F ×ˢ G,T lm := by
    filter_upwards [approx] with z hz
    intro s
    obtain ⟨yn,yb,ap⟩ := hz s
    obtain ⟨bound,p,hp,⟨l,hl,cl⟩,⟨m,hm,cm⟩⟩ := peaks z s
    have tol := peak_centers hR hH bound hp cl cm
    have close : |a*X z/Y z-m/l|≤u+err := by
      have tri := abs_sub_le (a*X z/Y z) (w z) (m/l)
      rw [abs_sub_comm (a*X z/Y z) (w z)] at tri
      dsimp [u]
      linarith
    refine mem_iUnion.mpr ⟨(l,m),mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hl,hm⟩,?_⟩⟩
    change |X z-Y z/a*(m/l)|≤(D/|a|)*(u+err)
    rw [show X z-Y z/a*(m/l)=Y z/a*(a*X z/Y z-m/l) by field_simp [ha,yn],abs_mul,abs_div]
    exact mul_le_mul (div_le_div_of_nonneg_right yb (abs_nonneg _)) close (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans yb) (abs_nonneg _))
  calc
    _ ≤ _ := measure_mono_ae subset
    _ ≤ _ := measure_biUnion_finset_le (F ×ˢ G) T
    _ ≤ ∑ _lm ∈ F ×ˢ G,M := sum_le_sum (fun lm _ => mass lm)
    _ = _ := by simp [nsmul_eq_mul]
end
end BanajiYu.Signed.Peaks
#print axioms BanajiYu.Signed.Peaks.peak_centers
#print axioms BanajiYu.Signed.Peaks.original_ratio_mass
