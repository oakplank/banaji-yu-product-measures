import CadenceSubsequence

/-! The physical offset discrepancy is the difference of two ordinary
Birkhoff averages, starting one original tick apart. -/
namespace BanajiYu.Signed.Cadence
open Finset Filter MeasureTheory MeasurableSpace
open scoped BigOperators Topology MeasureTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X] {P : Measure X} (F : Flow P)

theorem iterate_act {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (x : X) : ((F.act t)^[j]) x=F.act (j*t) x := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,F.zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_mul,one_mul]
    exact (F.add _ _ (mul_nonneg (Nat.cast_nonneg _) ht) ht x).symm

theorem discrepancy_average (f : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (m N : ℕ) (x : X) :
    discrepancy F f m N (t,x) = birkhoffAverage ℝ ((F.act t)^[m]) f N x-
      birkhoffAverage ℝ ((F.act t)^[m]) f N (F.act t x) := by
  have step (i : ℕ) (y : X) : (((F.act t)^[m])^[i]) y=F.act (((m:ℝ)*i)*t) y := by
    rw [← Function.iterate_mul,iterate_act F ht,Nat.cast_mul]
  have more (i : ℕ) : F.act (((m:ℝ)*i)*t) (F.act t x)=F.act (((m:ℝ)*i+1)*t) x := by
    rw [← F.add _ _ ht (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht)]
    congr 2
    ring
  simp only [discrepancy,sample,contrast,birkhoffAverage,birkhoffSum,step,more,smul_eq_mul,
    sum_sub_distrib,div_eq_inv_mul,mul_sub]

theorem condExp_fixed_of_ae [IsProbabilityMeasure P] {T : X → X} (mp : MeasurePreserving T P P)
    (g : X → ℝ) (ig : Integrable g P) (fixed : ∀ᵐ x ∂P,g (T x)=g x) :
    P[g | invariants T] =ᵐ[P] g := by
  have iter (j : ℕ) : ∀ᵐ x ∂P,g (T^[j] x)=g x := by
    induction j with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ j ih =>
      filter_upwards [ih,(mp.iterate j).quasiMeasurePreserving.ae fixed] with x h1 h2
      rw [Function.iterate_succ_apply',h2,h1]
  filter_upwards [ae_all_iff.mpr iter,FractalGeometry.Ergodic.birkhoff_ae mp ig] with x hx conv
  have ev : (fun n : ℕ => birkhoffAverage ℝ T g n x) =ᶠ[atTop] fun _ => g x := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [birkhoffAverage,birkhoffSum,hx,sum_const,card_range,nsmul_eq_mul,smul_eq_mul,← mul_assoc]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]
  exact tendsto_nhds_unique conv (tendsto_const_nhds.congr' ev.symm)

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.discrepancy_average
#print axioms BanajiYu.Signed.Cadence.condExp_fixed_of_ae
