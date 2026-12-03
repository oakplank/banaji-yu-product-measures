import SparseAnchorIndices
import ThinCoefficients

/-! A fixed number of chunks reaches a bounded terminal frequency.
Its first chosen scale stays uniformly above zero for every moving cut. -/
namespace BanajiYu.Signed.Peaks
open Finset Thin
open scoped BigOperators
noncomputable section

theorem discount_pos {σ : ℕ → ℝ} {ρ : ℝ} (hp : 0<ρ) (floor : ∀ j,ρ ≤ |σ j|) (j : ℕ) : 0 < |discount σ j| :=
  (pow_pos hp j).trans_le (discount_ge hp.le floor j)

theorem discount_span {σ : ℕ → ℝ} {ρ : ℝ} (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (floor : ∀ j,ρ ≤ |σ j|)
    {i j N : ℕ} (lo : i ≤ j) (hi : j ≤ i + N) : |discount σ i| *ρ^N ≤ |discount σ j| := by
  let l := j-i
  have eqn : j=i+l := by dsimp [l]; omega
  have ml := discount_ge (σ := fun z => σ (i+z)) hp (fun z => floor (i+z)) l
  have eqp : discount σ j=discount σ i*discount (fun z => σ (i+z)) l := by
    rw [eqn,discount,prod_range_add]
    rfl
  rw [eqp,abs_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hp hu (by dsimp [l]; omega : l≤N)).trans ml) (abs_nonneg _)

theorem scaled_anchor_geometry {σ : ℕ → ℝ} {ρ d : ℝ} (hp : 0<ρ) (hu : ρ ≤ 1) (hd : 0<d)
    (floor : ∀ j,ρ ≤ |σ j|) (ceil : ∀ j,|σ j| ≤ 1/4) {h cut start : ℕ} (z : ℕ → Fin h)
    (hcut : cut ≤ start*h) (near : start*h ≤ cut+h) (L : ℕ) :
    let I := fun j => chunkIndex h cut start z (L-j)
    let s := fun j => |discount σ (I j)| *d
    (∀ j,0<s j) ∧ (∀ j,s (j+1)/s j ≤ (ρ^(2*h))⁻¹) ∧
      s 0*(4:ℝ)^(h*L) ≤ d ∧ d*ρ^(2*h) ≤ s L := by
  let b := chunkIndex h cut start z
  let I := fun j => b (L-j)
  let s := fun j => |discount σ (I j)| *d
  have pos (j) : 0<s j := mul_pos (discount_pos hp floor _) hd
  change (∀ j,0<s j) ∧ (∀ j,s (j+1)/s j ≤ (ρ^(2*h))⁻¹) ∧ _ ∧ _
  refine ⟨pos,?_,?_,?_⟩
  · intro j
    have gaps := (reverse_indices z hcut L).2 j
    have step := discount_span hp.le hu floor gaps.1 gaps.2
    rw [inv_eq_one_div,div_le_div_iff₀ (pos j) (pow_pos hp _),one_mul]
    dsimp only [s,I,b]
    linarith only [mul_le_mul_of_nonneg_right step hd.le]
  · have late : h*L ≤ I 0 := by
      simpa only [I,b,Nat.sub_zero,Nat.mul_comm h L] using (chunk_bounds z hcut L).1
    have bound := (discount_le ceil (I 0)).trans
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) late)
    rw [one_div_pow] at bound
    have big : (0:ℝ)<4^(h*L) := by positivity
    have raw := (le_div_iff₀ big).mp bound
    change |discount σ (I 0)| *d*4^(h*L) ≤ d
    nlinarith only [mul_le_mul_of_nonneg_right raw hd.le]
  · have early : I L ≤ 2*h := by
      have lt := (z start).isLt
      simp only [I,b,chunkIndex,Nat.sub_self,Nat.add_zero]
      omega
    have bound := (pow_le_pow_of_le_one hp.le hu early).trans (discount_ge hp.le floor (I L))
    change d*ρ^(2*h) ≤ |discount σ (I L)| *d
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_right bound hd.le

theorem marked_amplitude {R : Type*} (w : ℕ → R) (v : R) (σ f : R → ℝ)
    {h : ℕ} (hp : 0<h) (cut start L : ℕ) (hcut : cut ≤ start*h) (j : ℕ) (hj : j∈markSet w v h start L) :
    let z := anchor w v hp
    let I := chunkIndex h cut start z (L-j)
    |coefficient (fun t => σ (w (cut+t))) (fun t => f (w (cut+t))) I| =
      2*Real.pi*(|discount (fun t => σ (w (cut+t))) I| *(|f v| /(2*Real.pi))) := by
  let z := anchor w v hp
  let I := chunkIndex h cut start z (L-j)
  have ix : cut+I=(start+(L-j))*h+(z (start+(L-j))).val := by
    simp only [I,chunkIndex,Nat.add_mul]
    omega
  have same : w (cut+I)=v := ix ▸ mark_value w v hp start L j hj
  change |discount _ I*f (w (cut+I))| =_
  rw [abs_mul,same]
  field_simp
  exact mul_comm _ _

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.scaled_anchor_geometry
#print axioms BanajiYu.Signed.Peaks.marked_amplitude
