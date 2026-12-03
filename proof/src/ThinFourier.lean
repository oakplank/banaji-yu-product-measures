import ThinConditionalPower
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Every finite selection of real fair-swap coefficients bounds the
Fourier modulus of the actual infinite signed binary law. -/
namespace BanajiYu.Signed.Thin
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology
noncomputable section

def centered (d : ℝ) (b : Bool) := if b then d else -d

theorem centered_char (d t : ℝ) :
    charFun ((PMF.uniformOfFintype Bool).toMeasure.map (centered d)) t=(Real.cos (t*d):ℂ) := by
  rw [charFun_apply_real,integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    PMF.integral_eq_sum,Fintype.sum_bool]
  simp [centered,PMF.uniformOfFintype_apply,Complex.real_smul,Complex.ofReal_cos,Complex.cos]
  ring

theorem bit_char (a t : ℝ) :
    ‖charFun ((PMF.uniformOfFintype Bool).toMeasure.map (bit a)) t‖=|Real.cos (t*(a/2))| := by
  have eqn : bit a=(·+a/2) ∘ centered (a/2) := by funext b; cases b <;> simp [centered,bit]
  rw [eqn,← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x+a/2)) (measurable_of_finite _),
    charFun_map_add_const,centered_char,norm_mul]
  simp only [Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,mul_one]

theorem binary_char_bound {a : ℕ → ℝ} (summ : Summable (fun j => |a j|)) (F : Finset ℕ) (t : ℝ) :
    ‖charFun (binaryLaw a) t‖ ≤ ∏ j ∈ F,|Real.cos (t*(a j/2))| := by
  let X := fun (j : ℕ) (w : ℕ → Bool) => bit (a j) (w j)
  let P := coins
  have mx (j) : Measurable (X j) := (measurable_of_finite (bit (a j))).comp (measurable_pi_apply j)
  have ind : iIndepFun X P := iIndepFun_infinitePi (fun j => measurable_of_finite (bit (a j)))
  let S := fun n (w : ℕ → Bool) => ∑ j ∈ range n,X j w
  have ms (n) : Measurable (S n) := (range n).measurable_fun_sum fun j _ => mx j
  have eqn (j : ℕ) : P.map (X j)=(PMF.uniformOfFintype Bool).toMeasure.map (bit (a j)) := by
    have ev := Measure.infinitePi_map_eval (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure) j
    rw [← ev,Measure.map_map (measurable_of_finite (bit (a j))) (measurable_pi_apply (X := fun _ : ℕ => Bool) j)]
    rfl
  have finite (n : ℕ) : ‖charFun (P.map (S n)) t‖=∏ j ∈ range n,|Real.cos (t*(a j/2))| := by
    have law := (ind.restrict (range n)).charFun_map_fun_finsetSum_eq_prod (fun j _ => (mx j).aemeasurable)
    change ‖charFun (P.map (fun w => ∑ j ∈ range n,X j w)) t‖=_
    rw [law,Finset.prod_apply,norm_prod]
    simp_rw [eqn,bit_char]
  have lim : TendstoInDistribution S atTop (binary a) (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun n => (ms n).aemeasurable) (measurable_binary a).aemeasurable
      (Eventually.of_forall fun w => (summ.of_norm_bounded (fun j => bit_bound (a j) (w j))).hasSum.tendsto_sum_nat)
  apply le_of_tendsto_of_tendsto (lim.tendsto_charFun t).norm tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (F.sup id+1)] with n hn
  rw [finite]
  have sub : F ⊆ range n := fun j hj => mem_range.mpr (by have h := le_sup (f := id) hj; change j ≤ F.sup id at h; omega)
  have split := prod_sdiff sub (f := fun j => |Real.cos (t*(a j/2))|)
  rw [← split]
  apply mul_le_of_le_one_left (prod_nonneg (fun _ _ => abs_nonneg _))
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.bit_char
#print axioms BanajiYu.Signed.Thin.binary_char_bound
