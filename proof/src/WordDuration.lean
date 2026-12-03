import RankWords
import CoupledPrefix

/-! The real logarithmic contraction of a word is a sum of the original
letter lengths. At a slightly slower exponential scale, almost every original
prefix is eventually short enough. -/
namespace BanajiYu.Signed.Threshold
open Finset Filter MeasureTheory ProbabilityTheory Prefix
open scoped Topology BigOperators ENNReal
noncomputable section
variable {ι : Type*} (S : System ι)

def letterLength (i : ι) := -Real.log |(S.map i).scale|

theorem length_pos (i : ι) : 0 < letterLength S i :=
  neg_pos.mpr (Real.log_neg (abs_pos.mpr (S.nonzero i)) (S.contract i))

theorem word_length (n : ℕ) (w : Word ι n) : -Real.log |(wordMap S w).scale| = ∑ i,letterLength S (w i) := by
  have mag : (wordMap S w).scale = ∏ i,(S.map (w i)).scale := by
    simp only [wordMap,composition_scale,← List.ofFn_comp',List.prod_ofFn]
  rw [mag,Finset.abs_prod,Real.log_prod (fun i _ => (abs_pos.mpr (S.nonzero (w i))).ne'),← sum_neg_distrib]
  rfl

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (p : PMF ι)

def meanLength := ∫ i,letterLength S i ∂p.toMeasure

theorem meanLength_pos : 0 < meanLength S p := by
  rw [meanLength,integral_pos_iff_support_of_nonneg (fun i => (length_pos S i).le) Integrable.of_finite]
  have eqn : Function.support (letterLength S) = Set.univ := Set.eq_univ_of_forall (fun i => (length_pos S i).ne')
  simp [eqn]

def shortWords (n : ℕ) (c : ℝ) := univ.filter (fun w : Word ι n => |(wordMap S w).scale| ≤ Real.exp (-(n:ℝ)*c))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem short_iff (n : ℕ) (c : ℝ) (w : Word ι n) : w ∈ shortWords S n c ↔ (n:ℝ)*c ≤ ∑ i,letterLength S (w i) := by
  have hb : 0 < |(wordMap S w).scale| := abs_pos.mpr (scale_ne S _)
  simp only [shortWords,mem_filter,mem_univ,true_and,← Real.log_le_iff_le_exp hb,← word_length S n w]
  constructor <;> intro h <;> linarith

theorem eventually_short {c : ℝ} (hc : c < meanLength S p) : ∀ᵐ u ∂digitMeasure (fun _ : ℕ => p),
    ∀ᶠ n : ℕ in atTop,(fun i : Fin n => u i) ∈ shortWords S n c := by
  let ρ := digitMeasure (fun _ : ℕ => p)
  have mp (i : ℕ) : MeasurePreserving (fun u : ℕ → ι => u i) ρ p.toMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => p.toMeasure) i
  have indep := iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure) (X := fun _ (x : ι) => x) (fun _ => measurable_id)
  have fresh := freshTail_of_rules (μ := ρ) (fun r (u : ℕ → ι) => u r) (letterLength S)
    (fun _ _ h => indep.indepFun (by omega)) (fun j =>
      ⟨(mp (j+1)).aemeasurable,(mp 1).aemeasurable,(mp (j+1)).map_eq.trans (mp 1).map_eq.symm⟩)
  have eqn : (∫ u,letterLength S (u 1) ∂ρ) = meanLength S p := by
    rw [meanLength,← (mp 1).map_eq,integral_map (mp 1).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  filter_upwards [fresh.ae_mean] with u hu
  rw [← eqn] at hc
  filter_upwards [hu.eventually_const_lt hc,eventually_gt_atTop (0:ℕ)] with n hn hpos
  rw [short_iff,Fin.sum_univ_eq_sum_range (fun i => letterLength S (u i))]
  have low := (lt_div_iff₀ (Nat.cast_pos.mpr hpos)).mp hn
  simpa only [mul_comm (n:ℝ) c,cumulative] using low.le

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.word_length
#print axioms BanajiYu.Signed.Threshold.eventually_short
