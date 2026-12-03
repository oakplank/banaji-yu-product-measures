import SignedClocks

/-! Physical renewal times for the original signed words. Each duration is
the negative logarithm of its own contraction magnitude. No lattice is used. -/
namespace BanajiYu.Signed.RealClock
open Finset Filter Set Prefix
open scoped BigOperators Topology
noncomputable section
variable {ι : Type*} {n : ℕ} (S : System ι)

def roof (R : Rule ι n) := -Real.log |slope S R|

theorem roof_pos (R : Rule ι n) : 0 < roof S R := by
  have thin : |(wordMap S R.thin).scale| < 1 := by
    change |(composition S (List.ofFn R.thin)).scale| < 1
    rw [List.ofFn_succ]
    change |(S.map (R.thin 0)).scale*(composition S _).scale| < 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (scale_le_one S _)).trans_lt (S.contract _)
  have strict : |slope S R| < 1 := by
    change |(wordMap S R.thin).scale*(wordMap S R.thick).scale| < 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (scale_le_one S _)).trans_lt thin
  exact neg_pos.mpr (Real.log_neg (abs_pos.mpr (slope_ne S R)) strict)

theorem roof_scale (R : Rule ι n) : Real.exp (-roof S R) = |slope S R| := by
  rw [roof,neg_neg,Real.exp_log (abs_pos.mpr (slope_ne S R))]

structure State (S : System ι) (n : ℕ) where
  rule : ℕ → Rule ι n
  age : ℝ
  age_nonneg : 0 ≤ age
  inside : age < roof S (rule 0)
  reflected : Bool

variable {S} (P : State S n)
def elapsed (j : ℕ) := Prefix.cumulative (fun a => roof S (P.rule a)) j
@[simp] theorem elapsed_zero : elapsed P 0 = 0 := by simp [elapsed,Prefix.cumulative]
theorem elapsed_succ (j : ℕ) : elapsed P (j+1) = elapsed P j+roof S (P.rule j) := sum_range_succ _ _
theorem elapsed_mono : StrictMono (elapsed P) :=
  strictMono_nat_of_lt_succ fun j => by rw [elapsed_succ]; linarith [roof_pos S (P.rule j)]

section
variable [Fintype ι]
theorem cut_exists (t : ℝ) : ∃ j : ℕ,t < elapsed P (j+1) := by
  classical
  let inst : Nonempty (Rule ι n) := ⟨P.rule 0⟩
  let a := univ.inf' (univ_nonempty : (univ : Finset (Rule ι n)).Nonempty) (roof S)
  have ha : 0<a := (lt_inf'_iff _).mpr (fun v _ => roof_pos S v)
  obtain ⟨j,hj⟩ := exists_nat_gt (t/a)
  have tlt := (div_lt_iff₀ ha).mp hj
  have lower (v : Rule ι n) : a ≤ roof S v := inf'_le _ (mem_univ v)
  have cumulative : (j:ℝ)*a ≤ elapsed P j := by
    calc
      _ = ∑ _i ∈ range j,a := by simp
      _ ≤ _ := sum_le_sum fun i _ => lower (P.rule i)
  exact ⟨j,(tlt.trans_le cumulative).trans ((elapsed_mono P) (Nat.lt_succ_self j))⟩

def cut (t : ℝ) := Nat.find (cut_exists P (P.age+t))
theorem cut_spec (t : ℝ) (ht : 0≤t) :
    elapsed P (cut P t) ≤ P.age+t ∧ P.age+t < elapsed P (cut P t+1) := by
  refine ⟨?_,Nat.find_spec (cut_exists P (P.age+t))⟩
  cases h : cut P t with
  | zero => rw [elapsed_zero]; exact add_nonneg P.age_nonneg ht
  | succ j => exact le_of_not_gt (Nat.find_min (cut_exists P (P.age+t)) (show j < cut P t by omega))

theorem cut_zero : cut P 0 = 0 := by
  apply Nat.le_zero.mp
  apply Nat.find_min'
  simpa only [elapsed_succ,elapsed_zero,zero_add,add_zero] using P.inside

theorem cut_mono : Monotone (cut P) := by
  intro a b h
  apply Nat.find_min'
  exact (add_le_add (le_refl P.age) h).trans_lt (Nat.find_spec (cut_exists P (P.age+b)))

end

def weight (j : ℕ) := ∏ t ∈ range j,slope S (P.rule t)
@[simp] theorem weight_zero : weight P 0 = 1 := by simp [weight]
theorem weight_succ (j : ℕ) : weight P (j+1) = weight P j*slope S (P.rule j) := prod_range_succ _ _
theorem weight_abs (j : ℕ) : |weight P j| = Real.exp (-elapsed P j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [weight_succ,abs_mul,ih,← roof_scale,← Real.exp_add,elapsed_succ,neg_add]
theorem weight_anti : Antitone (fun j => |weight P j|) := antitone_nat_of_succ_le fun j => by
  rw [weight_succ,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (slope_le_one S _)

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.roof_pos
#print axioms BanajiYu.Signed.RealClock.cut_spec
#print axioms BanajiYu.Signed.RealClock.weight_abs
