import OriginalLattice

/-! Exact original finite-word disintegration. The input law can have any
signed contractions; this argument does not need integer clock lengths. -/
namespace BanajiYu.Signed
open Set Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

private theorem cons_word {n : ℕ} (p : PMF ι) (a : ι) (w : Word ι n) :
    iidWord p (n+1) (Fin.cons a w) = p a * iidWord p n w := by
  simp only [iidWord,wordLaw_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

omit [Fintype ι] in
private theorem cons_map {n : ℕ} (S : System ι) (a : ι) (w : Word ι n) :
    (wordMap S (Fin.cons a w)).eval = (S.map a).eval ∘ (wordMap S w).eval := by
  funext x
  simp only [wordMap,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,composition,
    Aff.eval_outer,Function.comp_apply]

private theorem measurable_aff (f : Aff) : Measurable f.eval := by unfold Aff.eval; fun_prop

theorem word_mass (S : System ι) (p : PMF ι) (μ : Measure ℝ)
    (stat : μ = ∑ a,p a • μ.map (S.map a).eval) (n : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    (∑ w : Word ι n, iidWord p n w * μ ((wordMap S w).eval ⁻¹' B)) = μ B := by
  classical
  induction n generalizing B with
  | zero =>
    have one : (⟨1,0⟩ : Aff).eval = id := funext (by intro x; simp [Aff.eval])
    simp [iidWord,wordMap,composition,one]
  | succ n ih =>
    let F := fun w : Word ι (n+1) => iidWord p (n+1) w * μ ((wordMap S w).eval ⁻¹' B)
    change ∑ w,F w = _
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp F,Fintype.sum_prod_type]
    have factor (a : ι) :
        (∑ w : Word ι n,F (Fin.cons a w)) = p a * μ ((S.map a).eval ⁻¹' B) := by
      rw [← ih _ (measurable_aff _ hB),mul_sum]
      exact sum_congr rfl fun w _ => by simp only [F,cons_word,cons_map,mul_assoc]; rfl
    change (∑ a,∑ w,F (Fin.cons a w)) = _
    simp only [factor]
    conv_rhs => rw [stat]
    simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.map_apply (measurable_aff _) hB,
      smul_eq_mul]

theorem original_word_sample {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : System ι) (p : PMF ι)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (stat : μ = ∑ a,p a • μ.map (S.map a).eval) (n : ℕ) :
    (((iidWord p n).toMeasure).prod μ).map
      (fun z : Word ι n × ℝ => (wordMap S z.1).eval z.2) = μ := by
  have mf : Measurable (fun z : Word ι n × ℝ => (wordMap S z.1).eval z.2) := by
    unfold Aff.eval
    exact ((measurable_of_countable (fun w : Word ι n => (wordMap S w).shift)).comp measurable_fst).add
      (((measurable_of_countable (fun w : Word ι n => (wordMap S w).scale)).comp measurable_fst).mul measurable_snd)
  ext B hB
  rw [Measure.map_apply mf hB,Measure.prod_apply (mf hB),lintegral_fintype]
  convert word_mass S p μ stat n B hB using 1
  exact sum_congr rfl fun w _ => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w),mul_comm]
    rfl

/-- The independently redrawn thick word, followed by a fresh original tail,
has precisely the original measure for any fixed length and residue modulus. -/
theorem original_disclosed_sample {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : System ι)
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (p : PMF ι)
    (stat : μ = ∑ a,p a • μ.map (S.map a).eval) (n q : ℕ) (t : Word ι 2) :
    ((((iidWord p n).bind (redraw S q t)).toMeasure).prod μ).map
      (fun z : Word ι n × ℝ => (wordMap S z.1).eval z.2) = μ := by
  rw [redraw_recovers_iidWord,original_word_sample S p stat]

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.word_mass
#print axioms BanajiYu.Signed.original_word_sample
#print axioms BanajiYu.Signed.original_disclosed_sample
