import HighPrefixLimit

/-! The inverse estimate for the actual coarse and fine prefix entropies.
For each fixed q and all deterministic comparable stops, their normalized
difference tends to zero in mean whenever the scalar rate is below log 2. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

def prefixExtra (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    (k j m : ℕ) (ω : ℕ → R) :=
  let π := (rulePrefix b d p k ω).toMeasure
  (dyadicBits π (j+m)-dyadicBits π j)*Real.log 2

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem prefix_extra_nonneg (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (k j m : ℕ) (ω : ℕ → R) : 0 ≤ prefixExtra b d p k j m ω := by
  let π := (rulePrefix b d p k ω).toMeasure
  have hp := rule_prefix_support d p hb hlt hM hr hd k ω
  change 0 ≤ (dyadicBits π (j+m)-dyadicBits π j)*Real.log 2
  rw [sub_mul,← meshH_in_bits π rad hp,← meshH_in_bits π rad hp,← mesh_chain π rad hp]
  exact sum_nonneg fun i _ => mul_nonneg (sum_nonneg fun _ _ => measureReal_nonneg)
    (component_nonneg _ (fun _ _ => measureReal_nonneg) i)

omit [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)] in
theorem prefix_extra_integrable (μ : Measure (ℕ → R)) [IsFiniteMeasure μ]
    (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (k j m : ℕ) :
    Integrable (prefixExtra b d p k j m) μ :=
  prefix_statistic_integrable μ b d p k (fun v => (dyadicBits v.toMeasure (j+m)-dyadicBits v.toMeasure j)*Real.log 2)

theorem mean_prefix_extra (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad ε : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (k j m L : ℕ) (hm : 0 < m) (he : 0 ≤ ε)
    (hs : b^k ≤ mesh j) (hL : mesh j ≤ (L:ℝ)*b^k) :
    let μ := digitMeasure (fun _ : ℕ => Q)
    (∫ ω, prefixExtra b d p k j m ω ∂μ) ≤ ε*m*Real.log 2+3+
      (∫ ω, prefixHigh b d p (b^k) rad ε k j m ω ∂μ)*(m*Real.log 2+Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1) := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  let C := m*Real.log 2+Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1
  let D := ε*m*Real.log 2+3
  let V := prefixHigh b d p (b^k) rad ε k j m
  have iv : Integrable (fun ω => V ω*C) μ := (prefix_high_integrable ..).mul_const C
  have h (ω) : prefixExtra b d p k j m ω ≤ D+V ω*C :=
    prefix_input_mass (rulePrefix b d p k ω).toMeasure (rule_prefix_support d p hb hlt hM hr hd k ω)
      (pow_pos hb k) j m hm hs hL he
  have v := integral_mono (prefix_extra_integrable μ b d p k j m) ((integrable_const D).add iv) h
  change (∫ ω, prefixExtra b d p k j m ω ∂μ) ≤ ∫ ω, D+V ω*C ∂μ at v
  rw [integral_add (integrable_const D) iv,integral_mul_const] at v
  simpa only [integral_const,probReal_univ,one_smul] using v

lemma small_threshold (α rad t : ℝ) (L : ℕ) (hα : α < Real.log 2) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2*rad ≤ ε⁻¹ ∧ (L:ℝ) ≤ ε⁻¹ ∧
      α < (1-ε)*Real.log 2 ∧ ε*Real.log 2 < t := by
  let B := |2*rad|+(L:ℝ)+1
  have Bp : 0 < B := by dsimp [B]; positivity
  have lg := Real.log_pos one_lt_two
  have pos : 0 < min 1 (min (1/B) (min ((Real.log 2-α)/Real.log 2) (t/Real.log 2))) :=
    lt_min zero_lt_one (lt_min (one_div_pos.mpr Bp) (lt_min (div_pos (sub_pos.mpr hα) lg) (div_pos ht lg)))
  obtain ⟨ε,he,h⟩ := exists_between pos
  have e1 := h.trans_le (min_le_left ..)
  have h' := h.trans_le (min_le_right ..)
  have eB := (lt_div_iff₀ Bp).mp (h'.trans_le (min_le_left ..))
  have h'' := h'.trans_le (min_le_right ..)
  have rate := (lt_div_iff₀ lg).mp (h''.trans_le (min_le_left ..))
  have small := (lt_div_iff₀ lg).mp (h''.trans_le (min_le_right ..))
  have bound {x : ℝ} (hx : x ≤ B) : x ≤ ε⁻¹ := by
    rw [← one_div,le_div_iff₀ he]
    exact (mul_le_mul_of_nonneg_right hx he.le).trans (by linarith)
  refine ⟨ε,he,e1,bound ?_,bound ?_,by linarith,small⟩
  · dsimp [B]; linarith [le_abs_self (2*rad),Nat.cast_nonneg (α := ℝ) L]
  · dsimp [B]; linarith [abs_nonneg (2*rad)]

theorem mean_prefix_surplus_vanish (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (K : ℕ → ℕ) (q L : ℕ) (hq : 0 < q)
    (hs : ∀ n, b^(K n) ≤ mesh n) (hL : ∀ n, mesh n ≤ (L:ℝ)*b^(K n))
    (hsub : rate Q b d p rad < Real.log 2) :
    let μ := digitMeasure (fun _ : ℕ => Q)
    Tendsto (fun n : ℕ => (∫ ω, prefixExtra b d p (K n) n (q*n) ω ∂μ)/((q*n:ℕ):ℝ)) atTop (𝓝 0) := by
  let μ := digitMeasure (fun _ : ℕ => Q)
  let X := fun n : ℕ => ∫ ω, prefixExtra b d p (K n) n (q*n) ω ∂μ
  let B := Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1
  change Tendsto (fun n : ℕ => X n/((q*n:ℕ):ℝ)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro t ht
  obtain ⟨ε,he,he1,diam,ha,sub,small⟩ := small_threshold _ rad t L hsub ht
  let V := fun n : ℕ => ∫ ω, prefixHigh b d p (b^(K n)) rad ε (K n) n (q*n) ω ∂μ
  have vlim : Tendsto V atTop (𝓝 0) := mean_high_vanish Q d p hb hlt hM hr hd K q L hq hs hL he he1 diam ha sub
  have div (c : ℝ) : Tendsto (fun n : ℕ => c/((q*n:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) c).comp (mul_width_atTop hq)
  have endlim : Tendsto (fun n : ℕ => 3/((q*n:ℕ):ℝ)+V n*(Real.log 2+B/((q*n:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero,zero_mul] using (div 3).add (vlim.mul ((tendsto_const_nhds (x := Real.log 2)).add (div B)))
  filter_upwards [endlim.eventually_lt_const (sub_pos.mpr small),eventually_gt_atTop (0:ℕ)] with n htail hn
  let m := q*n
  have hm : 0 < m := Nat.mul_pos hq hn
  have mr : 0 < (m:ℝ) := by exact_mod_cast hm
  have nonneg : 0 ≤ X n/(m:ℝ) := div_nonneg (integral_nonneg fun ω => prefix_extra_nonneg d p hb hlt hM hr hd _ _ _ ω) mr.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nonneg]
  have up := mean_prefix_extra Q d p hb hlt hM hr hd (K n) n m L hm he.le (hs n) (hL n)
  change X n ≤ ε*m*Real.log 2+3+V n*(m*Real.log 2+Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1) at up
  have eq : (ε*m*Real.log 2+3+V n*(m*Real.log 2+Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1))/m =
      ε*Real.log 2+(3/m+V n*(Real.log 2+B/m)) := by dsimp [B]; field_simp; ring
  apply (div_le_div_of_nonneg_right up mr.le).trans_lt
  rw [eq]
  linarith

end
end BanajiYu.Components

#print axioms BanajiYu.Components.prefix_extra_nonneg
#print axioms BanajiYu.Components.mean_prefix_extra
#print axioms BanajiYu.Components.mean_prefix_surplus_vanish
