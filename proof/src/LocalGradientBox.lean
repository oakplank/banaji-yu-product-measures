import OriginalGradientWindows
import BoxPrefixFaces

/-! A bounded open box of positive inputs stays inside one fixed gradient chart. -/
namespace BanajiYu.Signed.Bands
open Set Filter Finset MeasureTheory Chart Metric
open scoped Topology BigOperators
noncomputable section

theorem gradient_rectangle {k : ℕ} (x t : Fin (k+1) → ℝ) (pos : ∀ i,0<x i) {r : ℝ} (rp : 0<r) :
    ∃ (a b : Fin (k+1) → ℝ) (l D : ℝ),0<l ∧ 0<D ∧ x∈rectangle a b ∧
      (∀ y∈rectangle a b,∀ i,2*l≤y i ∧ y i≤D-1) ∧
      ∀ y∈rectangle a b,(fun i => t i*(y i)⁻¹)∈slopeBall (fun i => t i*(x i)⁻¹) r := by
  let u := univ.inf' univ_nonempty x
  let U := univ.sup' univ_nonempty x
  have hu : 0<u := (Finset.lt_inf'_iff _).2 (fun i _ => pos i)
  have hU : 0<U := (pos 0).trans_le (Finset.le_sup' x (mem_univ 0))
  let f := fun y : Fin (k+1) → ℝ => ∑ i,|t i*(y i)⁻¹-t i*(x i)⁻¹|
  have cont : ContinuousAt f x := by
    apply tendsto_finsetSum
    intro i _
    exact (((continuousAt_const.mul ((continuous_apply i).continuousAt.inv₀ (pos i).ne')).sub continuousAt_const).abs)
  have eq : f x=0 := by simp [f]
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (cont.eventually (gt_mem_nhds (eq ▸ rp : f x<r)))
  let ρ := min ε (min (u/2) 1)
  have pρ : 0<ρ := lt_min hε (lt_min (half_pos hu) zero_lt_one)
  let a := fun i => x i-ρ
  let b := fun i => x i+ρ
  refine ⟨a,b,u/4,U+2,by positivity,by positivity,rectangle_mem.mpr (fun i => ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩),?_,?_⟩
  · intro y hy i
    obtain ⟨h1,h2⟩ := rectangle_mem.mp hy i
    change x i-ρ<y i at h1
    change y i<x i+ρ at h2
    have lo : u≤x i := inf'_le x (mem_univ i)
    have hi : x i≤U := le_sup' x (mem_univ i)
    have hl : ρ≤u/2 := (min_le_right ..).trans (min_le_left ..)
    have hr : ρ≤1 := (min_le_right ..).trans (min_le_right ..)
    constructor <;> linarith
  · intro y hy
    apply sub
    apply (dist_pi_lt_iff hε).mpr
    intro i
    rw [Real.dist_eq,abs_lt]
    obtain ⟨h1,h2⟩ := rectangle_mem.mp hy i
    change x i-ρ<y i at h1
    change y i<x i+ρ at h2
    have he : ρ≤ε := min_le_left .. 
    constructor <;> linarith
end
end BanajiYu.Signed.Bands
#print axioms BanajiYu.Signed.Bands.gradient_rectangle
