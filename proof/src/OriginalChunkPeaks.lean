import SparsePhysicalCover
import SparseAnchorGeometry
import SparseRateBudget

/-! A cover for the actual tail law from a raw cut. All unselected thin
bits stay in that law. Marks identify true equal commutator sizes. -/
namespace BanajiYu.Signed.Peaks
open Finset MeasureTheory ProbabilityTheory Thin
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] {n : ℕ} (S : System ι)

abbrev thinTail (w : ℕ → Rule ι n) (cut : ℕ) :=
  binaryLaw (amplitudes S (fun j => w (cut+j)))

def anchorSize (v : Rule ι n) := |flipShift S v.thin|/(2*Real.pi)

omit [Fintype ι] in
theorem raw_chunk_cover (G : SwapGeometry S n) (v : Rule ι n) (moved : flipShift S v.thin ≠ 0)
    (w : ℕ → Rule ι n) {h : ℕ} (hh : 0<h) (cut L q r K : ℕ) (hK : G.lower⁻¹≤(K:ℝ))
    {η D : ℝ} (he : 0≤η) (half : η≤1/2) (small : (1+(G.lower^(2*h))⁻¹)*η<1/2)
    (miss : (range (L+1) \ markSet w v h (cut/h+1) L).card ≤ q) (few : 2*(q+r)≤L) :
    ∃ F : Finset ℝ,F.card ≤ (Icc (-⌈anchorSize S v*D+1⌉) ⌈anchorSize S v*D+1⌉).card*
        (2^L*(Icc (-(roundBudget K h:ℤ)) (roundBudget K h)).card^(2*(q+r))) ∧
      ∀ t : ℝ,|t| ≤ D*(4:ℝ)^(h*L) → Real.cos (η*Real.pi)^(r+1) < ‖charFun (thinTail S w cut) t‖ →
        ∃ z∈F,|t-z| ≤ 1/(2*(anchorSize S v*G.lower^(2*h))) := by
  classical
  let start := cut/h+1
  let z := anchor w v hh
  let I := fun j => chunkIndex h cut start z (L-j)
  let M := markSet w v h start L
  let R := fun j => w (cut+j)
  let σ := fun j => slope S (R j)
  let c := amplitudes S R
  let d := anchorSize S v
  let s := fun j => |discount σ (I j)| *d
  have dp : 0<d := div_pos (abs_pos.mpr moved) (mul_pos two_pos Real.pi_pos)
  have near := align_cut cut hh
  have g := scaled_anchor_geometry (d := d) G.lower_pos G.lower_lt.le dp
    (fun j => G.scale_floor (R j)) (fun j => G.quarter (R j)) z near.1 near.2 L
  change (∀ j,0<s j) ∧ (∀ j,s (j+1)/s j ≤ (G.lower^(2*h))⁻¹) ∧
    s 0*4^(h*L) ≤ d ∧ d*G.lower^(2*h) ≤ s L at g
  have summ := (coefficient_decay (σ := σ) (d := fun j => flipShift S (R j).thin) G.gap_pos G.lower_pos
    (fun j => G.scale_floor _) (fun j => G.quarter _) (fun j => G.adjusted _) (fun j => G.shift_ceil _) (fun j => G.shift_floor _)).1
  have inj : Set.InjOn I (M:Set ℕ) := (reverse_indices z near.1 L).1.mono (filter_subset _ _)
  have amp (j) (hj : j∈M) : |c (I j)| = 2*Real.pi*s j :=
    marked_amplitude w v (slope S) (fun R => flipShift S R.thin) hh cut start L near.1 j hj
  obtain ⟨F,count,cover⟩ := sparse_physical_cover (L := d*D) summ s g.1 L q r (roundBudget K h) M I inj amp he half
    (fun j => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_right (g.2.1 j) _) he) small)
    (fun j => by linarith only [g.2.1 j,roundBudget_bounds G.lower_pos hK h]) miss few
  refine ⟨F.image (fun k : ℤ => (k:ℝ)/s L),Finset.card_image_le.trans count,?_⟩
  intro t bt peak
  have Dp : 0≤D := by
    by_contra! neg
    linarith only [mul_neg_of_neg_of_pos neg (show (0:ℝ)<4^(h*L) by positivity),bt,abs_nonneg t]
  have bound : |s 0*t| ≤ d*D := by
    rw [abs_mul,abs_of_pos (g.1 0)]
    calc
      _ ≤ s 0*(D*4^(h*L)) := mul_le_mul_of_nonneg_left bt (g.1 0).le
      _ = s 0*4^(h*L)*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g.2.2.1 Dp
  obtain ⟨k,hk,dist⟩ := cover t bound peak
  refine ⟨(k:ℝ)/s L,mem_image_of_mem _ hk,?_⟩
  have eqn : t-(k:ℝ)/s L=(s L*t-k)/s L := by
    apply (eq_div_iff (g.1 L).ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ (g.1 L).ne',mul_comm t]
  rw [eqn,abs_div,abs_of_pos (g.1 L)]
  have pos : 0<d*G.lower^(2*h) := mul_pos dp (pow_pos G.lower_pos _)
  calc
    _ ≤ (1/2)/(d*G.lower^(2*h)) := div_le_div₀ (by norm_num) dist pos g.2.2.2
    _ = _ := by rw [div_div]

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.raw_chunk_cover
