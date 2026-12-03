import WordDuration
import RealSource

/-! Expectations for actual independently drawn thin and thick original words.
Each full physical roof has mean (n+2) times the mean single-letter duration. -/
namespace BanajiYu.Signed.Threshold
open Finset MeasureTheory ProbabilityTheory Prefix RealClock
open scoped ENNReal BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : System ι) (p : PMF ι)

theorem total_real {A : Type*} [Fintype A] (q : PMF A) : ∑ a,(q a).toReal=1 := by
  have h : ∑ a,q a=1 := by simpa only [tsum_fintype] using q.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => q.apply_ne_top a),h,ENNReal.toReal_one]

theorem original_word_length_mean (n : ℕ) : (∑ w : Word ι n,(iidWord p n w).toReal*(-Real.log |(wordMap S w).scale|)) =
    (n:ℝ)*meanLength S p := by
  let W := (iidWord p n).toMeasure
  let F := fun (u : ℕ → ι) (i : Fin n) => u i
  let ρ := digitMeasure (fun _ : ℕ => p)
  have mf : Measurable F := Measurable.of_eval fun i => measurable_pi_apply (i:ℕ)
  have eval (j : Fin n) : MeasurePreserving (fun w : Word ι n => w j) W p.toMeasure := by
    refine ⟨measurable_pi_apply j,?_⟩
    rw [show W=ρ.map F from (first_word_measure (fun _ : ℕ => p) n).symm,Measure.map_map (measurable_pi_apply j) mf]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => p.toMeasure) (j:ℕ)).map_eq
  have single (j : Fin n) : (∑ w : Word ι n,(iidWord p n w).toReal*letterLength S (w j))=meanLength S p := by
    have eqn : (∫ w,letterLength S (w j) ∂W) = meanLength S p := by
      rw [meanLength,← (eval j).map_eq,integral_map (eval j).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    simpa only [W,PMF.integral_eq_sum,smul_eq_mul] using eqn
  simp_rw [word_length,Finset.mul_sum]
  rw [sum_comm]
  simp only [single,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem raw_rule_mass {n : ℕ} (t : Word ι 2) (w : Word ι n) :
    rawRuleLaw p n ⟨t,w⟩ = iidWord p 2 t*iidWord p n w := by
  classical
  have each (v : Word ι 2) : ((iidWord p n).map (fun a => Rule.mk v a)) ⟨t,w⟩ =
      if t=v then iidWord p n w else 0 := by
    by_cases h : t=v
    · subst v
      simp [PMF.map_apply,tsum_fintype,Rule.mk.injEq]
    · simp [PMF.map_apply,tsum_fintype,Rule.mk.injEq,h]
  simp only [rawRuleLaw,PMF.bind_apply,tsum_fintype,each,mul_ite,mul_zero]
  simp

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem raw_mean (n : ℕ) (f : Rule ι n → ℝ) : (∫ R,f R ∂(rawRuleLaw p n).toMeasure) =
    ∑ t : Word ι 2,(iidWord p 2 t).toReal*∑ w : Word ι n,(iidWord p n w).toReal*f ⟨t,w⟩ := by
  let e : (Word ι 2 × Word ι n) ≃ Rule ι n :=
    ⟨fun a => ⟨a.1,a.2⟩,fun R => (R.thin,R.thick),fun _ => rfl,fun _ => rfl⟩
  rw [PMF.integral_eq_sum,← e.sum_comp (fun R => (rawRuleLaw p n R).toReal • f R),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  change (rawRuleLaw p n ⟨t,w⟩).toReal*f ⟨t,w⟩ = _
  rw [raw_rule_mass,ENNReal.toReal_mul,mul_assoc]

theorem raw_roof_mean (n : ℕ) : (∫ R,RealClock.roof S R ∂(rawRuleLaw p n).toMeasure) = ((n:ℝ)+2)*meanLength S p := by
  have per (t : Word ι 2) (w : Word ι n) : RealClock.roof S (Rule.mk t w) =
      -Real.log |(wordMap S t).scale| + -Real.log |(wordMap S w).scale| := by
    change -Real.log |(wordMap S t).scale*(wordMap S w).scale|=_
    have ht : |(wordMap S t).scale| ≠ 0 := (abs_pos.mpr (scale_ne S _)).ne'
    have hw : |(wordMap S w).scale| ≠ 0 := (abs_pos.mpr (scale_ne S _)).ne'
    rw [abs_mul,Real.log_mul ht hw,neg_add]
  have inner (t : Word ι 2) : (∑ w : Word ι n,(iidWord p n w).toReal*RealClock.roof S ⟨t,w⟩) =
      -Real.log |(wordMap S t).scale|+(n:ℝ)*meanLength S p := by
    simp_rw [per,mul_add]
    rw [sum_add_distrib,← sum_mul,total_real,one_mul,original_word_length_mean]
  rw [raw_mean]
  simp_rw [inner,mul_add]
  rw [sum_add_distrib,← sum_mul,total_real,one_mul,original_word_length_mean]
  push_cast
  ring

end
end BanajiYu.Signed.Threshold

#print axioms BanajiYu.Signed.Threshold.original_word_length_mean
#print axioms BanajiYu.Signed.Threshold.raw_roof_mean
