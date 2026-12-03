import RealPrefixes
import RealMeasurable
import RealCutBound

/-! A finite shape records which original rules retire in a physical step.
Only its initial segment is read. The age and sign remain in the translation. -/
namespace BanajiYu.Signed.RealClock
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n) (τ : ℝ)

abbrev Shape := (i : Fin k) → Fin (capacity (C i).sys n τ+1) ×
  (Fin (capacity (C i).sys n τ) → Rule (Fin (C i).size) n)

def lookup (v : Shape C τ) (i : Fin k) (a : Fin (v i).1.val) : Rule (Fin (C i).size) n :=
  (v i).2 ⟨a.val,a.isLt.trans_le (Nat.le_of_lt_succ (v i).1.isLt)⟩

abbrev Picks (v : Shape C τ) := (i : Fin k) → (a : Fin (v i).1.val) →
  Choice (C i).sys (C i).q (lookup C τ v i a)

def shape (P : Paths C) : Shape C τ := fun i =>
  (⟨cut (P i) τ,Nat.lt_succ_of_le (cut_le_capacity (C i).sys n τ (P i))⟩,fun a => (P i).rule a)

def shapeLaw (v : Shape C τ) : PMF (Picks C τ v) := wordLaw fun i =>
  wordLaw fun a => choiceLaw (C i).sys (C i).q (lookup C τ v i a)

theorem shape_entropy (v : Shape C τ) : nats (shapeLaw C τ v) =
    ∑ i,∑ a : Fin (v i).1.val,Real.log (Fintype.card (Choice (C i).sys (C i).q (lookup C τ v i a))) := by
  simp only [shapeLaw,nats_wordLaw,nats_choiceLaw]

def vectorDigit (P : Paths C) (v : Shape C τ) (z : Picks C τ v) (i : Fin k) : ℝ :=
  sign (P i)*Real.exp (P i).age*∑ a : Fin (v i).1.val,
    weight (P i) a*thickOffset (S := (C i).sys) (lookup C τ v i a) (z i a).val

theorem measurable_shape : Measurable (shape C τ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.prodMk
  · apply measurable_to_countable'
    intro v
    have eqn : (fun P : Paths C => (shape C τ P i).1) ⁻¹' {v} = {P | cut (P i) τ = v.val} :=
      Set.ext fun _ => Fin.ext_iff
    change MeasurableSet ((fun P : Paths C => (shape C τ P i).1) ⁻¹' {v})
    rw [eqn]
    exact ((measurable_cut τ).comp (measurable_pi_apply i)) (measurableSet_singleton v.val)
  · apply Measurable.of_eval
    intro a
    exact (measurable_rule a).comp (measurable_pi_apply i)

theorem measurable_vectorDigit (v : Shape C τ) (z : Picks C τ v) (i : Fin k) :
    Measurable fun P => vectorDigit C τ P v z i := by
  apply Measurable.mul ((measurable_sign.comp (measurable_pi_apply i)).mul
    (Real.measurable_exp.comp (measurable_age.comp (measurable_pi_apply i))))
  exact univ.measurable_fun_sum fun a _ => ((measurable_weight a).comp (measurable_pi_apply i)).mul_const _

private def offsetBound (i : Fin k) := ∑ R : Rule (Fin (C i).size) n,
  ∑ w : Word (Fin (C i).size) n,|thickOffset (S := (C i).sys) R w|

private theorem offset_le (i : Fin k) (R : Rule (Fin (C i).size) n) (w : Word (Fin (C i).size) n) :
    |thickOffset (S := (C i).sys) R w| ≤ offsetBound C i :=
  (single_le_sum (fun a _ => abs_nonneg (thickOffset (S := (C i).sys) R a)) (mem_univ w)).trans
    (single_le_sum (fun b _ => sum_nonneg fun a _ => abs_nonneg (thickOffset (S := (C i).sys) b a)) (mem_univ R))

def digitBound := ∑ i,Real.exp (maxRoof (C i).sys n)*(capacity (C i).sys n τ)*(offsetBound C i)

theorem digitBound_nonneg : 0≤digitBound C τ := sum_nonneg fun _i _ =>
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem vectorDigit_bound (P : Paths C) (v : Shape C τ) (z : Picks C τ v) (i : Fin k) :
    |vectorDigit C τ P v z i| ≤ digitBound C τ := by
  let e := Real.exp (maxRoof (C i).sys n)
  let M := offsetBound C i
  have hM : 0≤M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hn : (v i).1.val ≤ capacity (C i).sys n τ := Nat.le_of_lt_succ (v i).1.isLt
  have se : Real.exp (P i).age ≤ e := Real.exp_le_exp.mpr ((P i).inside.le.trans (roof_le_max ..))
  have point (a : Fin (v i).1.val) : |weight (P i) a*thickOffset (S := (C i).sys) (lookup C τ v i a) (z i a).val| ≤ M := by
    rw [abs_mul]
    have wle := weight_anti (P i) (Nat.zero_le a.val)
    change |weight (P i) a| ≤ |weight (P i) 0| at wle
    rw [weight_zero,abs_one] at wle
    exact (mul_le_of_le_one_left (abs_nonneg _) wle).trans (offset_le C i _ _)
  unfold vectorDigit
  rw [abs_mul,abs_mul,sign_abs,one_mul,Real.abs_exp]
  apply le_trans _ (single_le_sum (f := fun a => Real.exp (maxRoof (C a).sys n)*(capacity (C a).sys n τ)*(offsetBound C a))
    (fun a _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)) (mem_univ i))
  rw [mul_assoc]
  apply mul_le_mul se _ (abs_nonneg _) (Real.exp_pos _).le
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun a _ => point a)).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : ((v i).1.val:ℝ) ≤ capacity (C i).sys n τ) hM)

def step (hτ : 0≤τ) (P : Paths C) : Paths C := fun i => advance (P i) τ hτ

theorem measurable_step (hτ : 0≤τ) : Measurable (step C τ hτ) :=
  Measurable.of_eval fun i => (measurable_advance τ hτ).comp (measurable_pi_apply i)

theorem iterate_step (hτ : 0≤τ) (j : ℕ) (P : Paths C) (i : Fin k) :
    ((step C τ hτ)^[j] P) i = advance (P i) (j*τ) (mul_nonneg (Nat.cast_nonneg j) hτ) := by
  rw [← iterate_advance]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact congrArg (fun Q => advance Q τ hτ) ih

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.shape_entropy
#print axioms BanajiYu.Signed.RealClock.measurable_shape
#print axioms BanajiYu.Signed.RealClock.vectorDigit_bound
#print axioms BanajiYu.Signed.RealClock.iterate_step
