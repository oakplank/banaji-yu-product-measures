import UniformDeficit

/-! Start with coarse observations of the original infinite scalar laws.
Choose the block size after observing an entropy rate with positive slack.
The resulting lower estimate works at every sufficiently large width. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass ConstantStride Filter
open scoped ENNReal BigOperators Topology
noncomputable section

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

def observed (Q : PMF R) (b : ℝ) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u)) (rad : ℝ) (j : ℕ) :=
  ∫ ω, meshH (ruleLaw b d p ω) rad j ∂(digitMeasure (fun _ : ℕ => Q))

lemma observation_cut {b rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hr : 0 ≤ rad) :
    ∃ l : ℕ, ∀ j : ℕ, 0 < j → ∃ N : ℕ, N ≠ 0 ∧ (rad+1)*b^N ≤ mesh j ∧ mesh (j+l) ≤ b^N := by
  have pos : 0 < rad+1 := by linarith
  obtain ⟨l,hl⟩ := exists_depth (a := 1) (b := (2:ℝ)⁻¹) (by norm_num) (by norm_num) (div_pos hb pos)
  have ml : mesh l ≤ b/(rad+1) := by simpa only [mesh,inv_pow,one_mul] using hl
  refine ⟨l,?_⟩
  intro j hj
  have mj : 0 < mesh j := by unfold mesh; positivity
  have sml : mesh j < 1 := by
    change ((2:ℝ)^j)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hj.ne')
  let h := exists_depth (a := rad+1) hb.le hlt mj
  let N := firstDepth (rad+1) b (mesh j) h
  have spec := firstDepth_spec h
  have hn : N ≠ 0 := by
    intro hz
    have reach : (rad+1)*b^N ≤ mesh j := spec.1
    rw [hz,pow_zero,mul_one] at reach
    linarith
  refine ⟨N,hn,spec.1,?_⟩
  obtain ⟨o,ho⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have prev := spec.2 o (show o < N by omega)
  have hlow : mesh j*b ≤ (rad+1)*b^N := by
    rw [ho,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right prev.le hb.le
  calc
    mesh (j+l) = mesh j*mesh l := by simp [mesh,pow_add,mul_comm]
    _ ≤ mesh j*(b/(rad+1)) := mul_le_mul_of_nonneg_left ml mj.le
    _ ≤ b^N := by rw [← mul_div_assoc,div_le_iff₀ pos,mul_comm (b^N)]; exact hlow

/-- If the original mean mesh entropy per dyadic level exceeds s infinitely
often, its component deficits below any smaller nonnegative rate r are o(m).
The estimate is uniform over every starting level. No separation is required. -/
theorem deficit_from_observed_rate (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad r s : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (hrr : 0 ≤ r) (hrs : r < s)
    (often : ∃ᶠ j : ℕ in atTop, s < observed Q b d p rad j / j) :
    ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ,
      (∫ ω, deficit b d p rad (r*m) j m ω ∂(digitMeasure (fun _ : ℕ => Q))) ≤ (r*m)*ε := by
  have hrad := (div_nonneg hM (sub_pos.mpr hlt).le).trans hr
  obtain ⟨l,hl⟩ := observation_cut hb hlt hrad
  let K := ⌈rad+1⌉₊
  let L := ⌈rad⌉₊
  let C := Real.log 3 + Real.log (2*(K:ℝ)+1) + r*l
  have grow := (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hrs)).eventually_gt_atTop C
  obtain ⟨j,ho,hj,hbig⟩ := (often.and_eventually ((eventually_gt_atTop (0:ℕ)).and grow)).exists
  have hpos : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [lt_div_iff₀ hpos] at ho
  change C < j*(s-r) at hbig
  obtain ⟨N,hN,hscaled,hbottom⟩ := hl j hj
  let inst : NeZero N := ⟨hN⟩
  let β := b^N
  let g := groupD N b d
  let q := groupP N p
  let Q' := groupQ N Q
  have hb' : β < 1 := pow_lt_one₀ hb.le hlt hN
  have hβ := pow_pos hb N
  have pos := sub_pos.mpr hb'
  have eqR : rad*(1-β)/(1-β) = rad := mul_div_cancel_right₀ _ pos.ne'
  have hd' (v : RuleBlock N R) (z : Letters A v) : |g v z| ≤ rad*(1-β) :=
    finite_block_bound N hb _ (fun i => (hd (v i) (z i)).trans ((div_le_iff₀ (sub_pos.mpr hlt)).mp hr))
  have obs := block_entropy_from_observation N Q hb hlt hM hr d p hd j hscaled
  change observed Q b d p rad j ≤ (∑ v, (Q' v).toReal*binEntropy β (g v) (q v))+Real.log 3 at obs
  have hsl : r*((j+l:ℕ):ℝ)+Real.log (2*(K:ℝ)+1) < ∑ v, (Q' v).toReal*binEntropy β (g v) (q v) := by
    dsimp [C] at hbig
    push_cast
    nlinarith
  let B := ∑ v, ∑ z, |info β (g v) (q v) z|
  let V := ∑ v, |binEntropy β (g v) (q v)|
  have hi (v) (z) : info β (g v) (q v) z ≤ B := (le_abs_self _).trans
    ((single_le_sum (fun y _ => abs_nonneg (info β (g v) (q v) y)) (mem_univ z)).trans
      (single_le_sum (fun w _ => sum_nonneg (s := univ) (fun x _ => abs_nonneg (info β (g w) (q w) x))) (mem_univ v)))
  have hv (v) : |binEntropy β (g v) (q v)| ≤ V :=
    single_le_sum (fun w _ => abs_nonneg (binEntropy β (g w) (q w))) (mem_univ v)
  have unif := uniform_deficit Q' g q hβ hb' (mul_nonneg hrad pos.le) eqR.le hd' hi hv
    (j+l) K L (by omega) hbottom (by rw [eqR]; exact Nat.le_ceil _) (by rw [eqR]; exact Nat.le_ceil _) hrr hsl
  intro ε he
  obtain ⟨m₀,hm₀⟩ := unif ε he
  refine ⟨m₀,?_⟩
  intro m hm j'
  let F := fun ν => let P := table ν (mesh j') (mesh (j'+m)) (cells rad j') (cells rad (j'+m))
                    ∑ i, row P i * max 0 (r*m-entropy P i)
  change (∫ ω, F (ruleLaw b d p ω) ∂(digitMeasure (fun _ : ℕ => Q))) ≤ _
  rw [regroup_integral N Q hb hlt d p hd F (measurable_deficit ..)]
  exact hm₀ m hm j'

end
end BanajiYu.Components

#print axioms BanajiYu.Components.deficit_from_observed_rate
