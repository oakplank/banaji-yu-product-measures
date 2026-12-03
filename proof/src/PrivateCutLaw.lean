import MovingAffineCut
import SeriesCut

/-! The finite private prefix is sampled independently of the true
shifted coordinate law, even when different prefixes realize one point. -/
namespace BanajiYu.Signed.Coding
open Set Finset MeasureTheory ProbabilityTheory Components Prefix Thin
open scoped ENNReal BigOperators
noncomputable section
local instance {J : Type*} {m : ℕ} : DecidableEq (Rule J m) := Classical.decEq _
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : System ι) (q n : ℕ)

theorem measurable_privateInput (r : ℕ → Rule ι n) : Measurable (privateInput S q n r) := by
  apply (measurable_value (pairedSystem S n)).comp
  exact Measurable.of_eval fun j =>
    (measurable_of_finite (fun b : Private S q n => draw S q n (r j,b))).comp (measurable_pi_apply j)

theorem private_input_law (r : ℕ → Rule ι n) :
    MeasurePreserving (privateInput S q n r) (privateLaw S q n) (conditional S q n r) := by
  let z := zip_iid (PMF.uniformOfFintype Bool) (tableLaw S q n)
  refine ⟨measurable_privateInput S q n r,?_⟩
  have hz : (randomLaw S q n).map zipStreams=privateLaw S q n := z.map_eq
  rw [← hz,Measure.map_map (measurable_privateInput S q n r) z.measurable]
  rfl

theorem prefix_sample (G : SwapGeometry S n) (r : ℕ → Rule ι n) (m : ℕ) :
    MeasurePreserving (fun z : Word (Private S q n) m × ℝ => (addressMap S q n r m z.1).eval z.2)
      ((iidWord (auxiliary S q n) m).toMeasure.prod (conditional S q n (fun j => r (j+m)))) (conditional S q n r) := by
  let D := Private S q n
  let F := fun (z : ℕ → D) => (fun i : Fin m => z i, fun j : ℕ => z (j+m))
  have mf : Measurable F := (Measurable.of_eval fun i => measurable_pi_apply i.val).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (j+m))
  let A := (iidWord (auxiliary S q n) m).toMeasure
  have cut : MeasurePreserving F (privateLaw S q n) (A.prod (privateLaw S q n)) :=
    ⟨mf,cut_joint (D := fun _ => D) (fun _ => auxiliary S q n) m⟩
  let X := fun (z : Word D m × ℝ) => (addressMap S q n r m z.1).eval z.2
  have mX : Measurable X :=
    ((measurable_of_finite (fun v : Word D m => (addressMap S q n r m v).shift)).comp measurable_fst).add
      (((measurable_of_finite (fun v : Word D m => (addressMap S q n r m v).scale)).comp measurable_fst).mul measurable_snd)
  let H := ((MeasurePreserving.id A).prod (private_input_law S q n (fun j => r (j+m)))).comp cut
  refine ⟨mX,?_⟩
  rw [← H.map_eq,Measure.map_map mX H.measurable,← (private_input_law S q n r).map_eq]
  exact congrArg (fun g => (privateLaw S q n).map g) (funext fun z => (private_after S q n G r z m).symm)

theorem conditional_prefix_mixture (G : SwapGeometry S n) (r : ℕ → Rule ι n) (m : ℕ) :
    conditional S q n r=∑ v : Word (Private S q n) m,iidWord (auxiliary S q n) m v •
      (conditional S q n (fun j => r (j+m))).map (addressMap S q n r m v).eval := by
  have mp := prefix_sample S q n G r m
  ext B mB
  rw [← mp.map_eq,Measure.map_apply mp.measurable mB,Measure.prod_apply (mp.measurable mB),lintegral_fintype,
    Measure.finsetSum_apply]
  apply sum_congr rfl
  intro v _
  have mv : Measurable (addressMap S q n r m v).eval := by unfold Aff.eval; fun_prop
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply mv mB,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),mul_comm]
  rfl

end
end BanajiYu.Signed.Coding
#print axioms BanajiYu.Signed.Coding.private_input_law
#print axioms BanajiYu.Signed.Coding.prefix_sample
#print axioms BanajiYu.Signed.Coding.conditional_prefix_mixture
