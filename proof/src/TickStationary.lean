import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Tactic

/-! Stationarity at unit ticks for a finite, signed renewal clock. The joint
weight at each legal age and sign is the original rule weight. The law
seen just at fresh positive renewals recovers the original rule law. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
abbrev State (R : Type*) := R × ℕ × Bool

def raw (Q : PMF R) (L : R → ℕ) : Measure (State R) :=
  ∑ r, Q r • ∑ i ∈ range (L r), (Measure.dirac (r,i,false)+Measure.dirac (r,i,true))

def step (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (x : State R) : Measure (State R) :=
  if x.2.1+1 < L x.1 then Measure.dirac (x.1,x.2.1+1,x.2.2)
  else ∑ t,Q t • Measure.dirac (t,0,x.2.2 ^^ flip x.1)

def fresh (B : Set R) : Set (State R) := {x | x.1 ∈ B ∧ x.2.1 = 0 ∧ x.2.2 = false}

private def total (Q : PMF R) (L : R → ℕ) (f : State R → ℝ≥0∞) :=
  ∑ r, Q r * ∑ i ∈ range (L r), (f (r,i,false)+f (r,i,true))

private lemma raw_integral (Q : PMF R) (L : R → ℕ) (f : State R → ℝ≥0∞) :
    ∫⁻ x, f x ∂raw Q L = total Q L f := by
  simp only [raw,total,lintegral_finsetSum_measure,lintegral_smul_measure,lintegral_add_measure,
    lintegral_dirac,smul_eq_mul]

private lemma raw_apply (Q : PMF R) (L : R → ℕ) (E : Set (State R)) (mE : MeasurableSet E) :
    raw Q L E = total Q L (E.indicator (fun _ => 1)) := by
  rw [← raw_integral,lintegral_indicator mE]
  simp

private lemma next (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (x : State R) (f : State R → ℝ≥0∞) :
    ∫⁻ y, f y ∂step Q L flip x =
      if x.2.1+1 < L x.1 then f (x.1,x.2.1+1,x.2.2) else ∑ t,Q t*f (t,0,x.2.2 ^^ flip x.1) := by
  by_cases h : x.2.1+1 < L x.1 <;> simp [step,h,lintegral_finsetSum_measure,
    lintegral_smul_measure,lintegral_dirac,smul_eq_mul]

private lemma ends (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑ i ∈ range n, if i+1 < n then f (i+1) else c) =
      (∑ i ∈ range (n-1), f (i+1)) + c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ]
  simp only [lt_self_iff_false,ite_false,Nat.add_one_sub_one]
  congr 1
  exact sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.mp hi; omega)

private lemma old (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ range n, f i) = (∑ i ∈ range (n-1), f (i+1)) + f 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using sum_range_succ' f m

private lemma invariant (Q : PMF R) (L : R → ℕ) (positive : ∀ r, 0 < L r) (flip : R → Bool)
    (f : State R → ℝ≥0∞) : total Q L (fun x => ∫⁻ y, f y ∂step Q L flip x) = total Q L f := by
  let F := fun r i => f (r,i,false)+f (r,i,true)
  let Z := ∑ t,Q t*F t 0
  have pair (r i) : (∫⁻ y, f y ∂step Q L flip (r,i,false))+
      (∫⁻ y, f y ∂step Q L flip (r,i,true)) = if i+1 < L r then F r (i+1) else Z := by
    simp only [next]
    by_cases h : i+1 < L r
    · simp [h,F]
    · cases flip r <;> simp [h,F,Z,mul_add,sum_add_distrib,add_comm]
  let core := fun r => ∑ i ∈ range (L r-1),F r (i+1)
  have row (r) : (∑ i ∈ range (L r),F r i) = core r+F r 0 := old _ (positive r) _
  have norm : (∑ r,Q r) = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
  unfold total
  simp_rw [pair,ends _ (positive _) _ Z]
  change (∑ r,Q r*(core r+Z)) = ∑ r,Q r*(∑ i ∈ range (L r),F r i)
  simp_rw [row,mul_add]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,norm,one_mul]

theorem raw_stationary (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) (flip : R → Bool) :
    (raw Q L).bind (step Q L flip) = raw Q L := by
  ext E hE
  let f := E.indicator (fun _ => (1:ℝ≥0∞))
  have ev (x : State R) : step Q L flip x E = ∫⁻ y, f y ∂step Q L flip x := by
    simp [f,lintegral_indicator hE]
  rw [Measure.bind_apply hE (measurable_of_countable _).aemeasurable]
  simp_rw [ev]
  rw [raw_integral,invariant Q L positive flip,raw_apply Q L E hE]

theorem raw_fresh (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) (B : Set R) :
    raw Q L (fresh B) = Q.toMeasure B := by
  classical
  rw [raw_apply Q L _ (Set.to_countable _).measurableSet,PMF.toMeasure_apply_fintype]
  unfold total
  apply sum_congr rfl
  intro r _
  by_cases hr : r ∈ B
  · simp [fresh,Set.indicator,hr,positive r]
  · simp [fresh,Set.indicator,hr]

def stationary (Q : PMF R) (L : R → ℕ) : Measure (State R) :=
  ((raw Q L) Set.univ)⁻¹ • raw Q L

private lemma raw_finite (Q : PMF R) (L : R → ℕ) : (raw Q L) Set.univ ≠ ∞ := by
  rw [raw_apply _ _ _ MeasurableSet.univ]
  unfold total
  simp only [Set.indicator_univ]
  exact ENNReal.sum_ne_top.mpr fun r _ => ENNReal.mul_ne_top (Q.apply_ne_top r)
    (ENNReal.sum_ne_top.mpr fun _ _ => by norm_num)

theorem stationary_prob (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) :
    IsProbabilityMeasure (stationary Q L) := by
  have nonzero : (raw Q L) Set.univ ≠ 0 := by
    have h := measure_mono (μ := raw Q L) (Set.subset_univ (fresh (Set.univ : Set R)))
    rw [raw_fresh Q L positive,measure_univ] at h
    exact (zero_lt_one.trans_le h).ne'
  exact ⟨by rw [stationary,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel nonzero (raw_finite Q L)]⟩

theorem stationary_fresh_pos (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) :
    0 < stationary Q L (fresh Set.univ) := by
  rw [stationary,Measure.smul_apply,raw_fresh Q L positive,measure_univ (μ := Q.toMeasure),smul_eq_mul,mul_one]
  exact ENNReal.inv_pos.mpr (raw_finite Q L)

theorem stationary_step (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) (flip : R → Bool) :
    (stationary Q L).bind (step Q L flip) = stationary Q L := by
  ext E hE
  rw [Measure.bind_apply hE (measurable_of_countable _).aemeasurable,stationary,lintegral_smul_measure,
    ← Measure.bind_apply hE (measurable_of_countable _).aemeasurable,raw_stationary Q L positive flip,
    Measure.smul_apply]

theorem stationary_fresh (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) (B : Set R) :
    stationary Q L (fresh B) = stationary Q L (fresh Set.univ)*Q.toMeasure B := by
  rw [stationary,Measure.smul_apply,Measure.smul_apply,raw_fresh Q L positive,raw_fresh Q L positive,
    measure_univ (μ := Q.toMeasure),smul_eq_mul,smul_eq_mul,mul_one]

theorem stationary_legal (Q : PMF R) (L : R → ℕ) :
    ∀ᵐ x ∂stationary Q L, x.2.1 < L x.1 := by
  let D := {x : State R | ¬x.2.1 < L x.1}
  change stationary Q L D = 0
  rw [stationary,Measure.smul_apply,smul_eq_mul,raw_apply _ _ D (Set.to_countable _).measurableSet]
  suffices h : total Q L (D.indicator (fun _ => 1)) = 0 by rw [h,mul_zero]
  unfold total
  apply sum_eq_zero
  intro r _
  suffices h : (∑ i ∈ range (L r), (D.indicator (fun _ => (1:ℝ≥0∞)) (r,i,false)+
      D.indicator (fun _ => (1:ℝ≥0∞)) (r,i,true))) = 0 by rw [h,mul_zero]
  exact sum_eq_zero fun i hi => by simp [D,Set.indicator,mem_range.mp hi]

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.raw_stationary
#print axioms BanajiYu.Signed.Tick.raw_fresh
#print axioms BanajiYu.Signed.Tick.stationary_prob
#print axioms BanajiYu.Signed.Tick.stationary_step
#print axioms BanajiYu.Signed.Tick.stationary_fresh
#print axioms BanajiYu.Signed.Tick.stationary_fresh_pos
#print axioms BanajiYu.Signed.Tick.stationary_legal
