import PathReward
import SlotTrace

/-! A finite renewal reward calculation for rule-specific integer durations.
The correction removes the entrance bias even on a proper signed class. -/
namespace BanajiYu.Signed.Tick.Reward
open Finset MeasureTheory ProbabilityTheory Trace
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

def mean (Q : PMF R) (f : R → ℝ) := ∑ r,(Q r).toReal*f r
def rate (Q : PMF R) (L : R → ℕ) (H : R → ℝ) := mean Q H/mean Q (fun r => (L r:ℝ))
def earned (L : R → ℕ) (H : R → ℝ) (s : Slot L) := if s.2.1.val+1 < L s.1 then 0 else H s.1
def correction (L : R → ℕ) (H : R → ℝ) (c : ℝ) (s : Slot L) := H s.1-c*((L s.1:ℝ)-(s.2.1.val:ℝ))

omit [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem duration_pos (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) :
    0 < mean Q (fun r => (L r:ℝ)) := by
  have p : (∑ r,Q r) = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
  have pr : (∑ r,(Q r).toReal) = 1 := by rw [← ENNReal.toReal_sum (fun r _ => Q.apply_ne_top r),p,ENNReal.toReal_one]
  apply zero_lt_one.trans_le
  rw [← pr]
  apply sum_le_sum
  intro r _
  exact le_mul_of_one_le_right ENNReal.toReal_nonneg (by change (1:ℝ) ≤ (L r:ℝ); exact_mod_cast (show 1 ≤ L r from hp r))

omit [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem mean_correction (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0<L r) (H : R → ℝ) :
    (∑ r,(Q r).toReal*(H r-rate Q L H*(L r:ℝ))) = 0 := by
  let c := rate Q L H
  have expand (r : R) : (Q r).toReal*(H r-c*(L r:ℝ)) = (Q r).toReal*H r-c*((Q r).toReal*(L r:ℝ)) := by ring
  change (∑ r,(Q r).toReal*(H r-c*(L r:ℝ))) = 0
  simp_rw [expand,sum_sub_distrib,← mul_sum]
  change mean Q H-(mean Q H/mean Q (fun r => (L r:ℝ)))*mean Q (fun r => (L r:ℝ)) = 0
  rw [div_mul_cancel₀ _ (duration_pos Q L hp).ne',sub_self]

theorem one_reward (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0<L r) (flip : R → Bool) (H : R → ℝ) (s : Slot L) :
    earned L H s + (∫ t,correction L H (rate Q L H) t ∂slotStep Q L hp flip s) =
      rate Q L H+correction L H (rate Q L H) s := by
  classical
  let c := rate Q L H
  let u := correction L H c
  let v := fun x : State R => u (recover hp x)
  have mu : Measurable u := measurable_of_finite u
  have changeLaw : (∫ t,u t ∂slotStep Q L hp flip s) = ∫ x,v x ∂step Q L flip (embed s) :=
    integral_map (measurable_of_countable _).aemeasurable mu.aestronglyMeasurable
  change earned L H s + (∫ t,u t ∂slotStep Q L hp flip s) = c+u s
  rw [changeLaw]
  rcases s with ⟨r,⟨i,hi⟩,b⟩
  have recov (t : R) (j : ℕ) (d : Bool) (hj : j<L t) : recover hp (t,j,d) = (⟨t,⟨j,hj⟩,d⟩ : Slot L) := by
    unfold recover
    rw [dite_eq_left (show (t,j,d).2.1 < L (t,j,d).1 from hj)]
  have val (t : R) (j : ℕ) (d : Bool) (hj : j<L t) : v (t,j,d) = H t-c*((L t:ℝ)-(j:ℝ)) := by
    change correction L H c (recover hp (t,j,d)) = _
    rw [recov t j d hj]
    rfl
  by_cases stay : i+1 < L r
  · simp only [earned,step,embed,stay,ite_true,integral_dirac,zero_add]
    change v (r,i+1,b) = c+(H r-c*((L r:ℝ)-(i:ℝ)))
    rw [val r (i+1) b stay,Nat.cast_add,Nat.cast_one]
    ring
  · let next := fun t : R => (t,(0:ℕ),b ^^ flip r)
    have integr (t : R) : Integrable v (Q t • Measure.dirac (next t)) :=
      (integrable_dirac (by simp)).smul_measure (Q.apply_ne_top t)
    have ev (t : R) : v (next t) = H t-c*(L t:ℝ) := by simpa only [Nat.cast_zero,sub_zero] using val t 0 (b ^^ flip r) (hp t)
    have eqn : (∫ x,v x ∂step Q L flip (embed ⟨r,⟨i,hi⟩,b⟩)) = 0 := by
      simp only [step,embed,stay,ite_false]
      change (∫ x,v x ∂∑ t,Q t • Measure.dirac (next t)) = 0
      rw [integral_finsetSum_measure (s := univ) (fun t _ => integr t)]
      simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ev]
      exact mean_correction Q L hp H
    rw [eqn,add_zero]
    have endeq : i+1 = L r := by omega
    have he : (i:ℝ)+1 = (L r:ℝ) := by exact_mod_cast endeq
    simp only [earned,stay,ite_false,u,correction]
    rw [← he]
    ring

theorem block_reward (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0<L r) (flip : R → Bool) (H : R → ℝ) (n : ℕ) (s : Slot L) :
    let c := rate Q L H
    (∫ v,totalReward (earned L H) v+correction L H c v.2 ∂historyLaw (slotStep Q L hp flip) n s) =
      (n:ℝ)*c+correction L H c s := by
  let inst := slot_probability Q L hp flip
  exact history_reward _ _ _ _ (one_reward Q L hp flip H) n s

end
end BanajiYu.Signed.Tick.Reward

#print axioms BanajiYu.Signed.Tick.Reward.duration_pos
#print axioms BanajiYu.Signed.Tick.Reward.mean_correction
#print axioms BanajiYu.Signed.Tick.Reward.one_reward
#print axioms BanajiYu.Signed.Tick.Reward.block_reward
