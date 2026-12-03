import RuleKernel
import BernoulliBlocks

/-! Physical clock phases can range over a continuum. A measurable phase
may move each translation while its finite rule chooses the conditional
letter probabilities. All scalar laws are measurable in the initial phase. -/
namespace BanajiYu.Stationary
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Components
open scoped ENNReal BigOperators
noncomputable section

theorem finite_select {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z]
    (s : X → Z) (ms : Measurable s) (f : Z → X → ℝ) (mf : ∀ z,Measurable (f z)) :
    Measurable fun x => f (s x) x := by
  classical
  let g := fun x => ∑ z : Z, if s x = z then f z x else 0
  have eqn : g = fun x => f (s x) x := by funext x; simp [g]
  rw [← eqn]
  exact univ.measurable_fun_sum fun z _ => (mf z).ite (ms (measurableSet_singleton z)) measurable_const

variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSingletonClass R] [Fintype R]
  {A : R → Type*} [∀ r,Fintype (A r)] [∀ r,MeasurableSpace (A r)] [∀ r,MeasurableSingletonClass (A r)]

theorem measurable_phase_mass (T : Ω → Ω) (mT : Measurable T) (r : Ω → R) (mr : Measurable r)
    (p : (r : R) → PMF (A r)) (d : Ω → (u : R) → A u → ℝ) (md : ∀ u a,Measurable fun w => d w u a)
    (b : ℝ) {E : Set ℝ} (mE : MeasurableSet E) :
    Measurable fun w => (fullScalarLaw b (fun j => d (T^[j] w) (r (T^[j] w))) (fun j => p (r (T^[j] w)))) E := by
  let X := (ℕ → Seed A)
  let eval (j : ℕ) (z : Ω × X) := d (T^[j] z.1) (r (T^[j] z.1)) (z.2 j (r (T^[j] z.1)))
  let f (z : Ω × X) := ∑' j : ℕ,b^j*eval j z
  have me (j : ℕ) : Measurable (eval j) := by
    let s := fun z : Ω × X => T^[j] z.1
    have ms : Measurable s := (mT.iterate j).comp measurable_fst
    apply finite_select (fun z => r (s z)) (mr.comp ms) (fun u z => d (s z) u (z.2 j u))
    intro u
    apply finite_select (fun z : Ω × X => z.2 j u) ((measurable_pi_apply u).comp ((measurable_pi_apply j).comp measurable_snd)) (fun a z => d (s z) u a)
    exact fun a => (md u a).comp ms
  have mf : Measurable f := Measurable.tsum fun j => measurable_const.mul (me j)
  let prob := seeds p
  have eqn (w : Ω) : prob (Prod.mk w ⁻¹' (f ⁻¹' E)) =
      (fullScalarLaw b (fun j => d (T^[j] w) (r (T^[j] w))) (fun j => p (r (T^[j] w)))) E := by
    let path (j : ℕ) := r (T^[j] w)
    let pull := fun (x : X) (j : ℕ) => x j (path j)
    have mp : Measurable pull := Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply j)
    let scalar := fun (v : (j : ℕ) → A (path j)) => ∑' j : ℕ,b^j*d (T^[j] w) (path j) (v j)
    have msc : Measurable scalar := Measurable.tsum fun j => measurable_const.mul ((measurable_of_finite _).comp (measurable_pi_apply j))
    change _ = ((digitMeasure (fun j => p (path j))).map scalar) E
    rw [← seed_law p path,Measure.map_map msc mp,Measure.map_apply (msc.comp mp) mE]
    rfl
  exact (funext eqn) ▸ (measurable_measure_prodMk_left (ν := seeds p) (mf mE))

theorem measurable_phase_entropy (r : Ω → R) (mr : Measurable r)
    (p : (r : R) → PMF (A r)) (d : Ω → (u : R) → A u → ℝ) (md : ∀ u a,Measurable fun w => d w u a) (b : ℝ) :
    Measurable fun w => binEntropy b (d w (r w)) (p (r w)) := by
  apply finite_select r mr (fun u w => binEntropy b (d w u) (p u))
  intro u
  have iden (w : Ω) : binEntropy b (d w u) (p u) = ∑ a,((p u) a).toReal*info b (d w u) (p u) a :=
    (mean_info b (d w u) (p u)).symm.trans ((p u).integral_eq_sum _)
  simp_rw [iden]
  apply univ.measurable_fun_sum
  intro a _
  apply measurable_const.mul
  apply Measurable.neg
  apply Real.measurable_log.comp
  unfold binMass
  simp_rw [sum_filter]
  apply univ.measurable_fun_sum
  intro v _
  exact measurable_const.ite (measurableSet_eq_fun ((md u v).div_const b).floor ((md u a).div_const b).floor) measurable_const

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.measurable_phase_mass
#print axioms BanajiYu.Stationary.measurable_phase_entropy
