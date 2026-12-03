import BernoulliBlocks

/-! Pass from the explicit Bernoulli bound to a lower entropy estimate at
every coarse location and all sufficiently large component widths. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass ConstantStride Filter
open scoped ENNReal BigOperators Topology
noncomputable section

private lemma mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity

/-- For every dyadic starting cell there is an integer digit cutoff with at
most one block of overshoot. The same cutoff works for all later windows. -/
theorem window_cut {b : ℝ} (hb : 0 < b) (hlt : b < 1) (j : ℕ) :
    ∃ n : ℕ, b^n ≤ mesh j ∧ mesh j*b ≤ b^n := by
  let h := exists_depth (a := 1) hb.le hlt (mesh_pos j)
  let n := firstDepth 1 b (mesh j) h
  have spec := firstDepth_spec h
  refine ⟨n,by simpa only [one_mul] using spec.1,?_⟩
  by_cases hn : n = 0
  · rw [hn,pow_zero]
    have hm : mesh j ≤ 1 := by
      change ((2:ℝ)^j)⁻¹ ≤ 1
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact (mul_le_mul_of_nonneg_right hm hb.le).trans (by simpa using hlt.le)
  · obtain ⟨o,ho⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have prev := spec.2 o (show o < n by omega)
    rw [ho,pow_succ]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using prev.le) hb.le

lemma window_fine {b : ℝ} (hb : 0 < b) {a j m k n : ℕ} (ha : mesh a ≤ b)
    (hm : a*(k+1) ≤ m) (hc : mesh j*b ≤ b^n) : mesh (j+m) ≤ b^n*b^k := by
  have hmm : mesh m ≤ mesh (a*(k+1)) := by
    change ((2:ℝ)^m)⁻¹ ≤ ((2:ℝ)^(a*(k+1)))⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have hma : mesh (a*(k+1)) = (mesh a)^(k+1) := by simp only [mesh,pow_mul,inv_pow]
  have hm' := hmm.trans (hma.le.trans (pow_le_pow_left₀ (mesh_pos a).le ha _))
  calc
    mesh (j+m) = mesh j * mesh m := by simp [mesh,pow_add,mul_comm]
    _ ≤ mesh j * b^(k+1) := mul_le_mul_of_nonneg_left hm' (mesh_pos j).le
    _ = (mesh j*b)*b^k := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hb.le _)

lemma sampling_error {B V C D δ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun k : ℕ => ((B/2)^2/δ^2)/k + C*D*Real.exp (-(k*γ)) + (V^2/δ^2)/k) atTop (𝓝 0) := by
  have rate := tendsto_natCast_atTop_atTop.atTop_mul_const hγ
  have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp rate
  simpa only [zero_add,add_zero,mul_zero,Function.comp_apply] using
    ((tendsto_const_div_atTop_nhds_zero_nat ((B/2)^2/δ^2)).add
      ((tendsto_const_nhds (x := C*D)).mul e)).add (tendsto_const_div_atTop_nhds_zero_nat (V^2/δ^2))

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ r,Fintype (A r)] [∀ r,MeasurableSpace (A r)] [∀ r,MeasurableSingletonClass (A r)]

/-- At any rate r in nats per dyadic level below this block-entropy threshold,
the expected weighted component shortfall is o(m), uniformly in the starting
level. All information and entropy bounds are taken on the given finite rules. -/
theorem uniform_deficit (Q : PMF R) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    {b M rad B V r : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (hi : ∀ u x, info b (d u) (p u) x ≤ B)
    (hv : ∀ u, |binEntropy b (d u) (p u)| ≤ V)
    (a K L : ℕ) (ha : 0 < a) (hab : mesh a ≤ b) (hK : M/(1-b)+1 ≤ K)
    (hL : M/(1-b) ≤ L) (hrr : 0 ≤ r)
    (slack : r*a + Real.log (2*(K:ℝ)+1) < ∑ u, (Q u).toReal*binEntropy b (d u) (p u)) :
    ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ,
      (∫ ω, deficit b d p rad (r*m) j m ω ∂(digitMeasure (fun _ : ℕ => Q))) ≤ (r*m)*ε := by
  let J := ∑ u, (Q u).toReal*binEntropy b (d u) (p u)
  let C := 2*(K:ℝ)+1
  let δ := (J-r*a-Real.log C)/4
  let γ := J-r*a-Real.log C-2*δ
  let D := Real.exp (2*r*a)
  have hδ : 0 < δ := by dsimp [δ,J,C]; linarith
  have hγ : 0 < γ := by dsimp [γ,δ,J,C]; linarith
  intro ε hε
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp ((sampling_error (B := B) (V := V)
    (C := 2*(L:ℝ)+1) (D := D) (δ := δ) hγ).eventually_lt_const hε)
  refine ⟨(k₀+2)*a,?_⟩
  intro m hm j
  let k := m/a-1
  have hdiv : k₀+2 ≤ m/a := (Nat.le_div_iff_mul_le ha).mpr hm
  have he : k+1 = m/a := by dsimp [k]; omega
  have hpos : 0 < k := by omega
  have hk : 0 < (k:ℝ) := by exact_mod_cast hpos
  have hlow : a*(k+1) ≤ m := by rw [he,Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hup : m < (k+2)*a := (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have realup : (m:ℝ) ≤ ((k:ℝ)+2)*(a:ℝ) := by exact_mod_cast hup.le
  have hrup := mul_le_mul_of_nonneg_left realup hrr
  have hrate := (hk₀ k (by omega)).le
  obtain ⟨n,hn,hlo⟩ := window_cut hb hlt j
  have coeff : b^n*(M/(1-b)) ≤ L*mesh j :=
    (mul_le_mul hn hL (div_nonneg hM (sub_pos.mpr hlt).le) (mesh_pos j).le).trans_eq (mul_comm ..)
  let t := Real.exp (-(r*m))
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrr (Nat.cast_nonneg _)))
  have hlog : -Real.log t = r*m := by simp [t]
  have main := mean_deficit Q d p hb hlt hM hr hd hi hv (mul_pos hk hδ) (mul_pos hk hδ)
    j m n k K L hK coeff (window_fine hb hab hlow hlo) ht ht1
  change (∫ ω, deficit b d p rad (-Real.log t) j m ω ∂(digitMeasure (fun _ : ℕ => Q))) ≤
    (-Real.log t)*(k*(B/2)^2/(k*δ)^2 + (2*(L:ℝ)+1)*(Real.exp (k*δ+k*δ-k*J)*C^k)/t + k*V^2/(k*δ)^2) at main
  rw [hlog] at main
  apply main.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hrr (Nat.cast_nonneg _))
  have hc : 0 < C := by dsimp [C]; positivity
  have cpow : C^k = Real.exp (k*Real.log C) := by rw [Real.exp_nat_mul,Real.exp_log hc]
  have expB : (Real.exp (k*δ+k*δ-k*J)*C^k)/t ≤ D*Real.exp (-(k*γ)) := by
    rw [cpow,show t = Real.exp (-(r*m)) from rfl,← Real.exp_add,← Real.exp_sub,
      show D = Real.exp (2*r*a) from rfl,← Real.exp_add,Real.exp_le_exp]
    dsimp [γ]
    nlinarith [hrup]
  have bound := mul_le_mul_of_nonneg_left expB (show 0 ≤ 2*(L:ℝ)+1 by positivity)
  calc
    _ ≤ ((B/2)^2/δ^2)/k + (2*(L:ℝ)+1)*D*Real.exp (-(k*γ)) + (V^2/δ^2)/k := by
      have scaled : (2*(L:ℝ)+1)*(Real.exp (k*δ+k*δ-k*J)*C^k)/t ≤
          (2*(L:ℝ)+1)*D*Real.exp (-(k*γ)) := by simpa only [mul_div_assoc,mul_assoc] using bound
      have eq1 : k*(B/2)^2/(k*δ)^2 = ((B/2)^2/δ^2)/k := by field_simp [hk.ne',hδ.ne']
      have eq2 : k*V^2/(k*δ)^2 = (V^2/δ^2)/k := by field_simp [hk.ne',hδ.ne']
      rw [eq1,eq2]
      linarith
    _ ≤ _ := hrate

end
end BanajiYu.Components

#print axioms BanajiYu.Components.window_cut
#print axioms BanajiYu.Components.uniform_deficit
