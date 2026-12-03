import ThinCoefficients
import OriginalWordLaw
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! An iid signed affine series has the given invariant law. A finite
original word with an independent endpoint has that law at every depth. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix Thin
open scoped ENNReal BigOperators Topology
noncomputable section
variable {ι : Type*} (S : System ι)

def value (w : ℕ → ι) := ∑' j : ℕ,discount (fun i => (S.map (w i)).scale) j*(S.map (w j)).shift

theorem concat_eval (l : List ι) (v : ι) (x : ℝ) :
    (composition S (l.concat v)).eval x=(composition S l).eval ((S.map v).eval x) := by
  induction l with
  | nil => simp [composition,Aff.outer,Aff.eval]
  | cons a l ih => simp only [List.concat_cons,composition,Aff.eval_outer,ih]

theorem word_eval (w : ℕ → ι) (n : ℕ) (x : ℝ) :
    (wordMap S (fun i : Fin n => w i.val)).eval x =
      (∑ j ∈ range n,discount (fun i => (S.map (w i)).scale) j*(S.map (w j)).shift)+
        discount (fun i => (S.map (w i)).scale) n*x := by
  induction n generalizing x with
  | zero => simp [wordMap,composition,Aff.eval,discount]
  | succ n ih =>
    rw [wordMap,List.ofFn_succ',concat_eval]
    change (wordMap S (fun i : Fin n => w i.val)).eval ((S.map (w n)).eval x)=_
    rw [ih,sum_range_succ,show discount (fun i => (S.map (w i)).scale) (n+1)=
      discount (fun i => (S.map (w i)).scale) n*(S.map (w n)).scale from prod_range_succ _ _]
    simp only [Aff.eval]
    ring

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem measurable_value : Measurable (value S) := by
  apply Measurable.tsum
  intro j
  exact ((range j).measurable_fun_prod fun i _ =>
    (measurable_of_finite (fun a => (S.map a).scale)).comp (measurable_pi_apply i)).mul
    ((measurable_of_finite (fun a => (S.map a).shift)).comp (measurable_pi_apply j))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem summable_value {b : ℝ} (hb : 0 ≤ b) (hlt : b < 1) (bound : ∀ a,|(S.map a).scale| ≤ b)
    (w : ℕ → ι) : Summable (fun j => discount (fun i => (S.map (w i)).scale) j*(S.map (w j)).shift) := by
  let σ := fun i => (S.map (w i)).scale
  let d := fun i => (S.map (w i)).shift
  let M := ∑ a,|(S.map a).shift|
  have dom (i) : |d i| ≤ M := single_le_sum (f := fun a => |(S.map a).shift|) (fun a _ => abs_nonneg _) (mem_univ (w i))
  have hi (j : ℕ) : |discount σ j| ≤ b^j := discount_le (fun i => bound (w i)) j
  exact
    ((hasSum_geometric_of_lt_one hb hlt).summable.mul_right M).of_norm_bounded fun j => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hi j) (dom j) (abs_nonneg _) (pow_nonneg hb _)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem word_limit {b : ℝ} (hb : 0 ≤ b) (hlt : b < 1) (bound : ∀ a,|(S.map a).scale| ≤ b)
    (w : ℕ → ι) (x : ℝ) :
    Tendsto (fun n : ℕ => (wordMap S (fun i : Fin n => w i.val)).eval x) atTop (𝓝 (value S w)) := by
  let σ := fun i => (S.map (w i)).scale
  let d := fun i => (S.map (w i)).shift
  have hi (j : ℕ) : |discount σ j| ≤ b^j := discount_le (fun i => bound (w i)) j
  have summ : Summable (fun j => discount σ j*d j) := summable_value S hb hlt bound w
  have vanish : Tendsto (discount σ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hi j) (tendsto_pow_atTop_nhds_zero_of_lt_one hb hlt)
  have result := summ.hasSum.tendsto_sum_nat.add (vanish.mul_const x)
  simpa only [word_eval,zero_mul,add_zero,value,σ,d] using result

theorem original_series_law (p : PMF ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (stat : μ=∑ a,p a • μ.map (S.map a).eval) {b : ℝ} (hb : 0 ≤ b) (hlt : b < 1) (bound : ∀ a,|(S.map a).scale| ≤ b) :
    (digitMeasure (fun _ : ℕ => p)).map (value S)=μ := by
  let P := digitMeasure (fun _ : ℕ => p)
  let L := P.prod μ
  let X := fun (n : ℕ) (v : (ℕ → ι) × ℝ) => (wordMap S (fun i : Fin n => v.1 i.val)).eval v.2
  let Z := fun v : (ℕ → ι) × ℝ => value S v.1
  have mZ : Measurable Z := (measurable_value S).comp measurable_fst
  have mp (n : ℕ) : MeasurePreserving (X n) L μ := by
    let f := fun z : Word ι n × ℝ => (wordMap S z.1).eval z.2
    have mf : Measurable f := ((measurable_of_finite (fun w : Word ι n => (wordMap S w).shift)).comp measurable_fst).add
      (((measurable_of_finite (fun w : Word ι n => (wordMap S w).scale)).comp measurable_fst).mul measurable_snd)
    have word : MeasurePreserving (fun (w : ℕ → ι) (i : Fin n) => w i.val) P (iidWord p n).toMeasure :=
      ⟨Measurable.of_eval (fun i => measurable_pi_apply i.val),first_word_measure (fun _ : ℕ => p) n⟩
    exact (show MeasurePreserving f _ μ from ⟨mf,original_word_sample S p stat n⟩).comp (word.prod (MeasurePreserving.id μ))
  have h₁ := tendstoInDistribution_of_ae_tendsto (fun n => (mp n).aemeasurable) mZ.aemeasurable
    (Eventually.of_forall fun v => word_limit S hb hlt bound v.1 v.2)
  have h₂ : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ => L) μ :=
    tendstoInDistribution_of_identDistrib 0
      (fun n => ⟨(mp 0).aemeasurable,(mp n).aemeasurable,(mp 0).map_eq.trans (mp n).map_eq.symm⟩)
      ⟨(mp 0).aemeasurable,measurable_id.aemeasurable,(mp 0).map_eq.trans Measure.map_id.symm⟩
  have eqn := tendstoInDistribution_unique X h₁ h₂
  change (P.prod μ).map (value S ∘ Prod.fst)=μ.map id at eqn
  rwa [← Measure.map_map (measurable_value S) measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,Measure.map_id] at eqn

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.word_limit
#print axioms BanajiYu.Signed.Coding.original_series_law
