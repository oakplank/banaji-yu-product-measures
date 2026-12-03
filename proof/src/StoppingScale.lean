import ConstantStride

/-! The common stride has duration T in natural logarithmic units.
A dyadic target has logarithmic size n log 2. The stopping rule includes equality. -/

open Filter
open scoped Topology
namespace BanajiYu.Prefix
open BanajiYu.ConstantStride

noncomputable section

def depth (diam T : ℝ) (n : ℕ) : ℕ :=
  ⌈(Real.log diam + n * Real.log 2) / T⌉₊

theorem depth_le_iff {diam T : ℝ} (hd : 0 < diam) (hT : 0 < T) (n j : ℕ) :
    depth diam T n ≤ j ↔ diam * Real.exp (-T) ^ j ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hb := Real.exp_pos (-T)
  have hs : 0 < (2 : ℝ) ^ n := by positivity
  rw [depth, Nat.ceil_le, div_le_iff₀ hT,
    ← Real.log_le_log_iff (mul_pos hd (pow_pos hb j)) (inv_pos.mpr hs),
    Real.log_mul hd.ne' (pow_pos hb j).ne', Real.log_pow, Real.log_exp,
    Real.log_inv, Real.log_pow]
  constructor <;> intro h <;> linarith

theorem depth_eq_firstDepth {diam T : ℝ} (hd : 0 < diam) (hT : 0 < T) (n : ℕ) :
    depth diam T n = firstDepth diam (Real.exp (-T)) ((2 : ℝ) ^ n)⁻¹
      (exists_depth (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
        (by positivity)) := by
  obtain ⟨hreached, hminimal⟩ := firstDepth_spec (a := diam) (exists_depth
    (Real.exp_pos (-T)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
    (show 0 < ((2 : ℝ) ^ n)⁻¹ by positivity))
  apply le_antisymm ((depth_le_iff hd hT _ _).mpr hreached)
  by_contra! hlt
  exact ((hminimal _ hlt).not_ge) ((depth_le_iff hd hT _ _).mp le_rfl)

theorem depth_atTop {diam T : ℝ} (hT : 0 < T) : Tendsto (depth diam T) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  apply tendsto_nat_ceil_atTop.comp
  exact ((tendsto_atTop_add_const_left atTop (Real.log diam) hlin)).atTop_div_const hT

theorem depth_ratio {diam T : ℝ} (hd : 1 ≤ diam) (hT : 0 < T) :
    Tendsto (fun n : ℕ => (depth diam T n : ℝ) / n) atTop (𝓝 (Real.log 2 / T)) := by
  let c := Real.log 2 / T
  let K := Real.log diam / T + 1
  have hk := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) K
  have hu : Tendsto (fun n : ℕ => c + K / n) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add hk
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := c)) hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hp]
    calc
      c * ↑n ≤ (Real.log diam + n * Real.log 2) / T := by
        dsimp [c]
        rw [div_mul_eq_mul_div]
        gcongr
        linarith [Real.log_nonneg hd]
      _ ≤ _ := Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hp]
    have hnon : 0 ≤ (Real.log diam + n * Real.log 2) / T :=
      div_nonneg (add_nonneg (Real.log_nonneg hd)
        (mul_nonneg hp.le (Real.log_nonneg (by norm_num)))) hT.le
    calc
      _ ≤ (Real.log diam + n * Real.log 2) / T + 1 := (Nat.ceil_lt_add_one hnon).le
      _ = (c + K / n) * n := by dsimp [c, K]; field_simp; ring

/-- A geometric gap exp(-D m) at word depth m resolves different words at the
fine mesh in SSS. The strict inequality absorbs the fixed stopping overshoot. -/
theorem fine_mesh_le_gap {diam T D : ℝ} (hd : 1 ≤ diam) (hT : 0 < T) (q : ℕ)
    (hq : D / T < ((q + 1 : ℕ) : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ ((q + 1) * n))⁻¹ ≤
      Real.exp (-D * depth diam T n) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim := (tendsto_const_nhds (x := D)).mul (depth_ratio hd hT)
  have hbound : D * (Real.log 2 / T) < ((q + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [mul_div_left_comm]
    simpa only [mul_comm (Real.log 2) (D / T)] using mul_lt_mul_of_pos_right hq hlog
  filter_upwards [hlim.eventually_lt_const hbound, eventually_gt_atTop 0] with n h hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  change D * ((depth diam T n : ℝ) / n) < _ at h
  rw [← mul_div_assoc, div_lt_iff₀ hp] at h
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_inv,
    Real.log_pow, Real.log_exp, Nat.cast_mul]
  nlinarith

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.depth_le_iff
#print axioms BanajiYu.Prefix.depth_eq_firstDepth
#print axioms BanajiYu.Prefix.depth_atTop
#print axioms BanajiYu.Prefix.depth_ratio
#print axioms BanajiYu.Prefix.fine_mesh_le_gap
