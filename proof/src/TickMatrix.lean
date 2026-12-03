import TickStationary
import CommunicatingClass

/-! Express the actual stationary tick law and transition as a matrix on the
finite legal states. The original clock still uses its rule-specific duration. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
abbrev Slot (L : R → ℕ) := (r : R) × (Fin (L r) × Bool)
def embed {L : R → ℕ} (s : Slot L) : State R := (s.1,s.2.1.val,s.2.2)

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
private lemma embed_injective (L : R → ℕ) : Function.Injective (embed (L := L)) := by
  rintro ⟨r,a,s⟩ ⟨t,b,u⟩ h
  rcases Prod.mk.inj h with ⟨e,f⟩
  cases e
  rcases Prod.mk.inj f with ⟨i,c⟩
  congr 2
  exact Fin.ext i

private lemma legal_lintegral (L : R → ℕ) (ν : Measure (State R))
    (legal : ∀ᵐ x ∂ν, x.2.1 < L x.1) (f : State R → ℝ≥0∞) :
    ∫⁻ x, f x ∂ν = ∑ s : Slot L, f (embed s)*ν {embed s} := by
  classical
  let J := univ.image (embed (L := L))
  have cover : ∀ᵐ x ∂ν, x ∈ (J : Set (State R)) := legal.mono fun x h =>
    mem_image.mpr ⟨⟨x.1,⟨x.2.1,h⟩,x.2.2⟩,mem_univ _,rfl⟩
  calc
    _ = ∫⁻ x in J,f x ∂ν := by rw [Measure.restrict_eq_self_of_ae_mem cover]
    _ = _ := by
      rw [lintegral_finset,show J = _ from rfl,sum_image]
      exact fun _ _ _ _ he => embed_injective L he

omit [MeasurableSingletonClass R] in
theorem step_prob (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (s : State R) : IsProbabilityMeasure (step Q L flip s) := by
  constructor
  by_cases h : s.2.1+1 < L s.1
  · simp [step,h]
  · simp only [step,h,ite_false,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    simpa only [tsum_fintype] using Q.tsum_coe

theorem step_legal (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (s : State R) :
    ∀ᵐ x ∂step Q L flip s, x.2.1 < L x.1 := by
  let D := {x : State R | ¬x.2.1 < L x.1}
  change step Q L flip s D = 0
  by_cases h : s.2.1+1 < L s.1
  · simp [step,h,D,Set.indicator]
  · simp [step,h,Measure.finsetSum_apply,Measure.smul_apply,D,Set.indicator]
    intro i hzero
    exact ((hp i).ne' hzero).elim

def matrix (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (s t : Slot L) :=
  (step Q L flip (embed s)).real {embed t}

def weights (Q : PMF R) (L : R → ℕ) (s : Slot L) := (stationary Q L).real {embed s}

private lemma total_real (L : R → ℕ) (ν : Measure (State R)) [IsProbabilityMeasure ν]
    (legal : ∀ᵐ x ∂ν,x.2.1 < L x.1) : (∑ s : Slot L,ν.real {embed s}) = 1 := by
  have h := legal_lintegral L ν legal (fun _ => 1)
  simp only [lintegral_const,measure_univ,mul_one,one_mul] at h
  have ht := congrArg ENNReal.toReal h.symm
  simpa only [Measure.real,ENNReal.toReal_sum (fun s _ => measure_ne_top ν {embed (L := L) s}),ENNReal.toReal_one] using ht

theorem matrix_rows (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (s : Slot L) :
    (∑ t,matrix Q L flip s t) = 1 := by
  let inst := step_prob Q L flip (embed s)
  exact total_real L _ (step_legal Q L hp flip (embed s))

theorem weight_sum (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) :
    (∑ s,weights Q L s) = 1 := by
  let inst := stationary_prob Q L hp
  exact total_real L _ (stationary_legal Q L)

theorem weight_positive (Q : PMF R) (positive : ∀ r,0 < Q r) (L : R → ℕ) (hp : ∀ r,0 < L r) (s : Slot L) :
    0 < weights Q L s := by
  classical
  let ν := stationary Q L
  let inst := stationary_prob Q L hp
  let E : Set (State R) := {embed s}
  let f := fun r i => (Measure.dirac (r,i,false) E+Measure.dirac (r,i,true) E)
  have one : 1 ≤ f s.1 s.2.1.val := by
    rcases s with ⟨r,a,sg⟩
    cases sg <;> simp [f,E,embed,Set.indicator]
  have p : 0 < raw Q L E := by
    have good : 0 < ∑ i ∈ range (L s.1),f s.1 i := (zero_lt_one.trans_le one).trans_le
      (single_le_sum (s := range (L s.1)) (f := f s.1) (fun _ _ => bot_le) (mem_range.mpr s.2.1.isLt))
    simp only [raw,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.add_apply]
    exact (ENNReal.mul_pos_iff.mpr ⟨positive s.1,good⟩).trans_le
      (single_le_sum (s := univ) (f := fun r => Q r*∑ i ∈ range (L r),f r i) (fun _ _ => bot_le) (mem_univ s.1))
  have scale := stationary_fresh_pos Q L hp
  rw [stationary,Measure.smul_apply,raw_fresh Q L hp,measure_univ (μ := Q.toMeasure),smul_eq_mul,mul_one] at scale
  apply ENNReal.toReal_pos _ (measure_ne_top ν E)
  exact (ENNReal.mul_pos_iff.mpr ⟨scale,p⟩).ne'

theorem matrix_stationary (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0 < L r) (flip : R → Bool) (t : Slot L) :
    (∑ s,weights Q L s*matrix Q L flip s t) = weights Q L t := by
  let ν := stationary Q L
  let inst := stationary_prob Q L hp
  have mass := congrArg (fun η : Measure (State R) => η {embed t}) (stationary_step Q L hp flip)
  change ν.bind (step Q L flip) {embed t} = ν {embed t} at mass
  rw [Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable,
    legal_lintegral L ν (stationary_legal Q L)] at mass
  have finite (s : Slot L) : step Q L flip (embed s) {embed t}*ν {embed s} ≠ ∞ := by
    let prob := step_prob Q L flip (embed s)
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have ht := congrArg ENNReal.toReal mass
  rw [ENNReal.toReal_sum (fun s _ => finite s)] at ht
  simpa only [weights,matrix,Measure.real,ENNReal.toReal_mul,mul_comm] using ht

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.step_prob
#print axioms BanajiYu.Signed.Tick.step_legal
#print axioms BanajiYu.Signed.Tick.matrix_rows
#print axioms BanajiYu.Signed.Tick.weight_sum
#print axioms BanajiYu.Signed.Tick.weight_positive
#print axioms BanajiYu.Signed.Tick.matrix_stationary
