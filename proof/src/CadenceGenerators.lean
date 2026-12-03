import CadenceSubsequence
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! Finite intersections of a countable generator test ergodicity. -/
namespace BanajiYu.Signed.Cadence
open Set Filter MeasureTheory MeasurableSpace
open scoped ENNReal Topology MeasureTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

def cylinder (j : Finset ℕ) : Set X := ⋂ i ∈ j,natGeneratingSequence X i

theorem measurable_cylinder (j : Finset ℕ) : MeasurableSet (cylinder j : Set X) :=
  MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_natGeneratingSequence i

theorem cylinder_union (j k : Finset ℕ) : (cylinder (j ∪ k) : Set X)=cylinder j ∩ cylinder k := by
  ext x
  simp [cylinder,forall_and,or_imp]

theorem cylinder_system : IsPiSystem (range (cylinder (X := X))) := by
  rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ _
  exact ⟨j ∪ k,cylinder_union j k⟩

theorem cylinder_generates : generateFrom (range (cylinder (X := X)))=‹MeasurableSpace X› := by
  refine le_antisymm (generateFrom_le (by rintro s ⟨j,rfl⟩; exact measurable_cylinder j)) ?_
  refine (generateFrom_natGeneratingSequence X).symm.le.trans (generateFrom_mono ?_)
  rintro s ⟨i,rfl⟩
  exact ⟨{i},by simp [cylinder]⟩

def test (j : Finset ℕ) : X → ℝ := (cylinder j).indicator 1

theorem test_measurable (j : Finset ℕ) : Measurable (test (X := X) j) :=
  measurable_const.indicator (measurable_cylinder j)

theorem test_bound (j : Finset ℕ) (x : X) : |test j x| ≤ 1 := by
  classical
  by_cases hx : x ∈ (cylinder j : Set X) <;> simp [test,Set.indicator,hx]

theorem ergodic_of_test_averages {T : X → X} {P : Measure X} [IsProbabilityMeasure P]
    (mp : MeasurePreserving T P P) (a : Finset ℕ → ℝ)
    (av : ∀ j,∀ᵐ x ∂P,Tendsto (fun n : ℕ => birkhoffAverage ℝ T (test j) n x) atTop (𝓝 (a j))) :
    Ergodic T P := by
  have onSet (j : Finset ℕ) (s : Set X) (hs : MeasurableSet[invariants T] s) :
      (P.restrict s).real (cylinder j)=P.real s*a j := by
    have ig : Integrable (test j) P := Integrable.of_bound (test_measurable j).aestronglyMeasurable 1
      (Eventually.of_forall (test_bound j))
    have eqn : P[test j | invariants T] =ᵐ[P] fun _ => a j := by
      filter_upwards [FractalGeometry.Ergodic.birkhoff_ae mp ig,av j] with x hx ha
      exact tendsto_nhds_unique hx ha
    rw [← integral_indicator_one (measurable_cylinder j)]
    change (∫ x in s,test j x ∂P)=_
    rw [← setIntegral_condExp (invariants_le T) ig hs,integral_congr_ae (ae_restrict_of_ae eqn),setIntegral_const,smul_eq_mul]
  have val (j : Finset ℕ) : P.real (cylinder j)=a j := by
    simpa using onSet j univ MeasurableSet.univ
  refine ⟨mp,⟨?_⟩⟩
  intro s hs hi
  have eqn : P.restrict s = P s • P := by
    refine ext_of_generate_finite _ cylinder_generates.symm cylinder_system ?_ (by simp)
    rintro t ⟨j,rfl⟩
    have h := onSet j s ⟨hs,hi⟩
    rw [← val j] at h
    rw [Measure.smul_apply,smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    simpa only [measureReal_def,ENNReal.toReal_mul] using h
  have zero := congrArg (fun μ : Measure X => μ sᶜ) eqn
  simp only [Measure.restrict_apply hs.compl,compl_inter_self,measure_empty,Measure.smul_apply,smul_eq_mul] at zero
  rw [eventuallyEmptyOrUniv_iff']
  simpa using mul_eq_zero.mp zero.symm

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.cylinder_generates
#print axioms BanajiYu.Signed.Cadence.ergodic_of_test_averages
