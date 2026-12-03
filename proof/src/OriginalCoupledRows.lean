import SignedPairSources
import ThinRedraw
import IIDZip
import RuleKernel

/-! Independent raw words, a fair orientation and a table of independent
thick choices reproduce the original ordered words at every position. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix Thin Components
open scoped ENNReal BigOperators
noncomputable section

theorem zip_iid {A B : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] (p : PMF A) (q : PMF B) :
    MeasurePreserving zipStreams ((digitMeasure (fun _ : ℕ => p)).prod (digitMeasure (fun _ : ℕ => q)))
      (digitMeasure (fun _ : ℕ => paired p q)) := by
  refine ⟨measurable_zip,?_⟩
  unfold digitMeasure
  rw [independent_zip]
  exact congrArg Measure.infinitePi (funext fun _ : ℕ => (paired_measure p q).symm)

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : System ι) (q n : ℕ)
abbrev Table := (R : Rule ι n) → Choice S q R
abbrev tableLaw := wordLaw (fun R : Rule ι n => choiceLaw S q R)
abbrev auxiliary := paired (PMF.uniformOfFintype Bool) (tableLaw S q n)

def draw (x : Rule ι n × (Bool × Table S q n)) : WordPair ι n :=
  (oriented x.1.thin x.2.1,(x.2.2 x.1).val)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem table_pick (R : Rule ι n) : (tableLaw S q n).map (fun z => z R)=choiceLaw S q R := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (measurable_pi_apply R),tableLaw,Mask.product_word,Measure.infinitePi_map_eval]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem original_coupled_row (p : PMF ι) :
    (paired (rawRuleLaw p n) (auxiliary S q n)).map (draw S q n)=originalPairs n p := by
  change _ = (iidWord p 2).bind (fun t => (iidWord p n).map (fun z => (t,z)))
  rw [← independent_redraw p S q n]
  simp only [paired,auxiliary,PMF.map_bind,PMF.map_comp,swapLaw,PMF.bind_map,Function.comp_def]
  congr 1
  funext R
  congr 1
  funext b
  have h := congrArg (fun t : PMF (Choice S q R) => t.map (fun z => (oriented R.thin b,z.val))) (table_pick S q n R)
  simp only [PMF.map_comp,Function.comp_def] at h
  simpa only [draw,redraw,PMF.map_comp,Function.comp_def] using h

abbrev Randomness := (ℕ → Bool) × (ℕ → Table S q n)
abbrev randomLaw := (digitMeasure (fun _ : ℕ => PMF.uniformOfFintype Bool)).prod (seeds (fun R : Rule ι n => choiceLaw S q R))

def realizedWords (x : (ℕ → Rule ι n) × Randomness S q n) (j : ℕ) :=
  draw S q n (x.1 j,x.2.1 j,x.2.2 j)

omit [MeasurableSingletonClass ι] in
theorem original_coupled_stream (p : PMF ι) :
    MeasurePreserving (realizedWords S q n)
      ((digitMeasure (fun _ : ℕ => rawRuleLaw p n)).prod (randomLaw S q n))
      (digitMeasure (fun _ : ℕ => originalPairs n p)) := by
  classical
  let P := digitMeasure (fun _ : ℕ => rawRuleLaw p n)
  let a := zip_iid (PMF.uniformOfFintype Bool) (tableLaw S q n)
  let b := zip_iid (rawRuleLaw p n) (auxiliary S q n)
  let Q := paired (rawRuleLaw p n) (auxiliary S q n)
  have d : MeasurePreserving (fun (x : ℕ → Rule ι n × (Bool × Table S q n)) j => draw S q n (x j))
      (digitMeasure (fun _ : ℕ => Q)) (digitMeasure (fun _ : ℕ => originalPairs n p)) := by
    have md : Measurable (draw S q n) := measurable_of_finite _
    refine ⟨Measurable.of_eval (fun j => md.comp (measurable_pi_apply j)),?_⟩
    unfold digitMeasure
    rw [Measure.infinitePi_map_pi _ (fun _ : ℕ => md)]
    exact congrArg Measure.infinitePi (funext fun j => (PMF.toMeasure_map _ Q md).trans (congrArg PMF.toMeasure (original_coupled_row S q n p)))
  exact d.comp (b.comp ((MeasurePreserving.id P).prod a))

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.original_coupled_row
#print axioms BanajiYu.Signed.Coding.original_coupled_stream
