import RuleKernel
import BernoulliComponents

/-! Integrate the ordinary-grid defect bound in the actual iid rule law.
It holds at every starting level and can thus be averaged over levels. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section

theorem mean_le_of_exception {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (mf : Measurable f) {L u v : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ L) (hu : 0 ≤ u) (exc : μ.real {x | u < f x} ≤ v) :
    ∫ x, f x ∂μ ≤ u+L*v := by
  let E := {x | u < f x}
  have mE : MeasurableSet E := measurableSet_lt measurable_const mf
  have intf : Integrable f μ := Integrable.of_bound mf.aestronglyMeasurable L (Filter.Eventually.of_forall
    (fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2))
  have intI : Integrable (E.indicator (fun _ => L)) μ := (integrable_const L).indicator mE
  have h (x) : f x ≤ u + E.indicator (fun _ => L) x := by
    by_cases he : x ∈ E
    · rw [Set.indicator_of_mem he]
      linarith [(hf x).2]
    · rw [Set.indicator_of_notMem he,add_zero]
      exact le_of_not_gt he
  calc
    _ ≤ ∫ x, u + E.indicator (fun _ => L) x ∂μ := integral_mono intf ((integrable_const u).add intI) h
    _ = u + μ.real E * L := by rw [integral_add (integrable_const u) intI,integral_indicator_const L mE]; simp
    _ ≤ _ := by rw [mul_comm (μ.real E)]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left exc hL)

lemma component_nonneg {I J : Type*} [Fintype J] (P : I → J → ℝ) (hp : ∀ i j, 0 ≤ P i j) (i : I) :
    0 ≤ entropy P i := by
  have hr : 0 ≤ row P i := sum_nonneg (fun _ _ => hp ..)
  apply sum_nonneg
  intro j _
  apply Real.negMulLog_nonneg (div_nonneg (hp ..) hr)
  by_cases h : row P i = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne hr (Ne.symm h))).mpr (single_le_sum (fun k _ => hp i k) (mem_univ j))

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ r,Fintype (A r)] [∀ r,MeasurableSpace (A r)] [∀ r,MeasurableSingletonClass (A r)]

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem rule_prob (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (ω : ℕ → R) :
    IsProbabilityMeasure (ruleLaw b d p ω) := by
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  exact (Measurable.tsum (fun j => measurable_const.mul
    ((measurable_of_finite (d (ω j))).comp (measurable_pi_apply j)))).aemeasurable

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem rule_bounded {b M rad : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (hd : ∀ r a, |d r a| ≤ M) (ω : ℕ → R) :
    ∀ᵐ x ∂(ruleLaw b d p ω), |x| ≤ rad := by
  have m : Measurable (fun w : (j : ℕ) → A (ω j) => ∑' j, b^j*d (ω j) (w j)) :=
    Measurable.tsum fun j => measurable_const.mul ((measurable_of_finite _).comp (measurable_pi_apply j))
  apply (ae_map_iff m.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun w => (DyadicEntropy.scalar_tail_bounds hb.le hlt hM
    (fun j => d (ω j) (w j)) (fun j => hd ..) 0).1.trans hr)

def deficit (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (rad L : ℝ)
    (j m : ℕ) (ω : ℕ → R) : ℝ :=
  let P := table (ruleLaw b d p ω) (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  ∑ i, row P i * max 0 (L-entropy P i)

theorem measurable_deficit (b : ℝ) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    (rad L : ℝ) (j m : ℕ) : Measurable (deficit b d p rad L j m) := by
  let P := fun ω => table (ruleLaw b d p ω) (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  have mp (i v) : Measurable (fun ω => P ω i v) := measurable_table .. 
  have mr (i) : Measurable (fun ω => row (P ω) i) := univ.measurable_fun_sum fun v _ => mp i v
  have me (i) : Measurable (fun ω => entropy (P ω) i) := univ.measurable_fun_sum fun v _ =>
    Real.continuous_negMulLog.measurable.comp ((mp i v).div (mr i))
  exact univ.measurable_fun_sum fun i _ => (mr i).mul (measurable_const.max (measurable_const.sub (me i)))

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem deficit_bounds {b M rad L : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r)) (hd : ∀ r a, |d r a| ≤ M) (hL : 0 ≤ L)
    (j m : ℕ) (ω : ℕ → R) : 0 ≤ deficit b d p rad L j m ω ∧ deficit b d p rad L j m ω ≤ L := by
  let P := table (ruleLaw b d p ω) (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  let inst := rule_prob b d p ω
  have total := rows_total _ rad (rule_bounded hb hlt hM hr d p hd ω) j m
  have hrow (i) : 0 ≤ row P i := sum_nonneg fun _ _ => measureReal_nonneg
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hrow i) (le_max_left ..)),?_⟩
  calc
    _ ≤ ∑ i, row P i*L := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (max_le hL (sub_le_self _ (component_nonneg P (fun _ _ => measureReal_nonneg) i))) (hrow i)
    _ = _ := by rw [← sum_mul,show (∑ i, row P i) = 1 from total,one_mul]

set_option maxHeartbeats 650000 in
/-- Expected shortfall at any chosen coarse dyadic level j and width m.
Both sources of randomness have been integrated. The right hand side uses
the actual mean block entropy and two explicit sampling errors. -/
theorem mean_deficit (Q : PMF R) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    {b M B V c z rad t : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ r a, |d r a| ≤ M) (hi : ∀ r a, info b (d r) (p r) a ≤ B)
    (hv : ∀ r, |binEntropy b (d r) (p r)| ≤ V) (hc : 0 < c) (hz : 0 < z)
    (j m n k K L : ℕ) (hK : M/(1-b)+1 ≤ K) (hL : b^n*(M/(1-b)) ≤ L*mesh j)
    (hf : mesh (j+m) ≤ b^n*b^k) (ht : 0 < t) (ht1 : t ≤ 1) :
    let J := ∑ r, (Q r).toReal * binEntropy b (d r) (p r)
    let loss := k*(B/2)^2/c^2 + (2*(L:ℝ)+1)*(Real.exp (c+z-k*J)*(2*(K:ℝ)+1)^k)/t
    (∫ ω, deficit b d p rad (-Real.log t) j m ω ∂(digitMeasure (fun _ : ℕ => Q))) ≤
      (-Real.log t) * (loss + k*V^2/z^2) := by
  let loss := k*(B/2)^2/c^2 + (2*(L:ℝ)+1)*(Real.exp (c+z-k*∑ r, (Q r).toReal*binEntropy b (d r) (p r))*(2*(K:ℝ)+1)^k)/t
  have ht' := neg_nonneg.mpr (Real.log_nonpos ht.le ht1)
  have bound := deficit_bounds hb hlt hM hr d p hd ht' j m
  have hex := bernoulli_deficit Q d p hb hlt hM hd hi hv hc hz n k K L hK hL
    (show 0 < mesh j by unfold mesh; positivity) (show 0 < mesh (j+m) by unfold mesh; positivity)
    hf ht ht1 (cells rad j) (cells rad (j+m))
  change _ ≤ (-Real.log t) * (loss + k*V^2/z^2)
  rw [mul_add]
  apply mean_le_of_exception _ _ (measurable_deficit ..) ht' bound _ hex
  exact mul_nonneg ht' (by positivity)

end
end BanajiYu.Components

#print axioms BanajiYu.Components.mean_deficit
