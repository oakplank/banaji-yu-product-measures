import OriginalWordLaw
import RealRoofs

/-! Independent original thin and thick words form a single genuine
block system. Its invariant probability is exactly the original law. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix RealClock
open scoped ENNReal BigOperators Topology
noncomputable section
variable {A B : Type*}

def paired (p : PMF A) (q : PMF B) := p.bind fun a => q.map (Prod.mk a)

theorem paired_apply (p : PMF A) (q : PMF B) (a : A) (b : B) : paired p q (a,b)=p a*q b := by
  classical
  have row (u : A) : (q.map (Prod.mk u)) (a,b)=if a=u then q b else 0 := by
    by_cases h : a=u
    · subst u
      simp [PMF.map_apply]
    · simp [PMF.map_apply,h]
  simp only [paired,PMF.bind_apply,row,mul_ite,mul_zero]
  simp

theorem paired_measure [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] (p : PMF A) (q : PMF B) :
    (paired p q).toMeasure=p.toMeasure.prod q.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [show ({(a,b)} : Set (A × B))={a} ×ˢ {b} from Set.singleton_prod_singleton.symm,Measure.prod_prod,Set.singleton_prod_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),paired_apply]

variable {ι : Type*} (S : System ι) (n : ℕ)

abbrev WordPair (ι : Type*) (n : ℕ) := Word ι 2 × Word ι n

def pairedSystem : System (WordPair ι n) where
  map z := (wordMap S z.1).outer (wordMap S z.2)
  lo := S.lo
  hi := S.hi
  hull := S.hull
  nonzero z := slope_ne S ⟨z.1,z.2⟩
  contract z := by
    change |slope S (⟨z.1,z.2⟩ : Rule ι n)| < 1
    rw [← roof_scale]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (roof_pos S _))
  stable z x hx := full_mem S ⟨z.1,z.2⟩ z.2 hx

variable [Fintype ι] (p : PMF ι)
abbrev originalPairs := paired (iidWord p 2) (iidWord p n)

theorem paired_stationary (μ : Measure ℝ) (stat : μ=∑ a,p a • μ.map (S.map a).eval) :
    μ=∑ u,originalPairs n p u • μ.map ((pairedSystem S n).map u).eval := by
  ext E mE
  have ma (g : Aff) : Measurable g.eval := by unfold Aff.eval; fun_prop
  rw [Measure.finsetSum_apply,Fintype.sum_prod_type]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply (ma _) mE,originalPairs,paired_apply]
  rw [← word_mass S p μ stat 2 E mE]
  apply sum_congr rfl
  intro t _
  rw [← word_mass S p μ stat n ((wordMap S t).eval ⁻¹' E) (ma _ mE),mul_sum]
  apply sum_congr rfl
  intro w _
  rw [mul_assoc,show ((pairedSystem S n).map (t,w)).eval = (wordMap S t).eval ∘ (wordMap S w).eval from
    funext fun x => Aff.eval_outer (wordMap S t) (wordMap S w) x]
  rfl

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.paired_measure
#print axioms BanajiYu.Signed.Coding.paired_stationary
