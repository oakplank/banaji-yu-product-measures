import IndependentFamilies
import PhysicalThickLaw
import ThinFourier
import Mathlib.MeasureTheory.Group.Convolution

/-! The calibrated projection of the actual independent coordinate tails
is the convolution of the independent signed swaps and the thick law. -/
namespace BanajiYu.Signed.RealClock
open Set Finset MeasureTheory ProbabilityTheory Coding Thin Components Prefix
open scoped ENNReal BigOperators Convolution
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (P : Paths C) (e : Fin (k+1) → ℝ)

def levelCoeff (i : Fin (k+1)) := sign (P i)*Real.exp (P i).age*e i
def linearTail (x : Fin (k+1) → ℝ) := ∑ i,levelCoeff C P e i*x i
theorem measurable_linearTail : Measurable (linearTail C P e) :=
  Finset.univ.measurable_fun_sum (fun i _ => measurable_const.mul (measurable_pi_apply i))

def fixedOffset := ∑ i,levelCoeff C P e i*fixedThin (C i).sys n (P i).rule
abbrev allCoins := Measure.pi (fun _ : Fin (k+1) => coins)
def noiseValue (u : Fin (k+1) → ℕ → Bool) :=
  linearTail C P e (fun i => binary (amplitudes (C i).sys (P i).rule) (u i))+fixedOffset C P e
def noiseLaw := allCoins (k := k) |>.map (noiseValue C P e)

theorem measurable_noiseValue : Measurable (noiseValue C P e) :=
  ((measurable_linearTail C P e).comp (Measurable.of_eval (fun i =>
    (measurable_binary _).comp (measurable_pi_apply i)))).add measurable_const

instance : IsProbabilityMeasure (noiseLaw C P e) := ⟨by
  rw [noiseLaw,Measure.map_apply (measurable_noiseValue C P e) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem measurable_projectedThick : Measurable (projectedThick C P e) := by
  apply Finset.univ.measurable_fun_sum
  intro i _
  apply Measurable.mul _ measurable_const
  apply measurable_const.mul
  apply Measurable.tsum
  intro j
  apply measurable_const.mul
  let R := (P i).rule j
  let f := fun a : Choice (C i).sys (C i).q R => thickOffset (S := (C i).sys) R a.val
  exact (measurable_of_finite f).comp ((measurable_pi_apply R).comp
    ((measurable_pi_apply j).comp (measurable_pi_apply i)))

theorem affine_convolution (G : ∀ i,SwapGeometry (C i).sys n) :
    (inputProducts C (pathStreams C P)).map (linearTail C P e)=
      noiseLaw C P e ∗ (allTablesLaw C).map (projectedThick C P e) := by
  let Ω := (Fin (k+1) → ℕ → Bool) × Tables C
  let Q := (allCoins (k := k)).prod (allTablesLaw C)
  let X := fun (u : Ω) i => input (C i).sys (C i).q n (P i).rule (u.1 i,u.2 i)
  have both := pair_families (fun _ : Fin (k+1) => coins)
    (fun i => seeds (fun R : Rule (Fin (C i).size) n => choiceLaw (C i).sys (C i).q R))
  have mx : MeasurePreserving X Q (inputProducts C (pathStreams C P)) :=
    (apply_family _ _ _ (fun i =>
      (⟨measurable_input_at (C i).sys (C i).q n (P i).rule,rfl⟩ :
        MeasurePreserving (input (C i).sys (C i).q n (P i).rule) _ (conditional (C i).sys (C i).q n (P i).rule)))).comp both
  have coinsMap : MeasurePreserving (noiseValue C P e) _ (noiseLaw C P e) := ⟨measurable_noiseValue C P e,rfl⟩
  have tablesMap : MeasurePreserving (projectedThick C P e) (allTablesLaw C) _ := ⟨measurable_projectedThick C P e,rfl⟩
  have together := coinsMap.prod tablesMap
  rw [← mx.map_eq,Measure.map_map (measurable_linearTail C P e) mx.measurable,MeasureTheory.Measure.conv,
    ← together.map_eq,Measure.map_map (show Measurable (fun z : ℝ × ℝ => z.1+z.2) from measurable_fst.add measurable_snd) together.measurable]
  apply congrArg (fun f => Q.map f)
  funext v
  change (∑ i,levelCoeff C P e i*input (C i).sys (C i).q n (P i).rule (v.1 i,v.2 i))=
    noiseValue C P e v.1+projectedThick C P e v.2
  simp only [input_components _ _ _ (G _),noiseValue,linearTail,fixedOffset,projectedThick,
    mul_add,Finset.sum_add_distrib]
  rw [show (∑ i,(sign (P i)*Real.exp (P i).age*rawThick (C i).sys (C i).q n (P i).rule (v.2 i))*e i)=
      ∑ i,levelCoeff C P e i*rawThick (C i).sys (C i).q n (P i).rule (v.2 i) from
      sum_congr rfl (fun i _ => by dsimp [levelCoeff]; ring)]
  ring

theorem noise_modulus (t : ℝ) :
    ‖charFun (noiseLaw C P e) t‖=∏ i,‖charFun (binaryLaw (amplitudes (C i).sys (P i).rule)) (levelCoeff C P e i*t)‖ := by
  let f := fun (i : Fin (k+1)) (u : ℕ → Bool) => levelCoeff C P e i*binary (amplitudes (C i).sys (P i).rule) u
  have mf (i) : Measurable (f i) := measurable_const.mul (measurable_binary _)
  let X := fun i (u : Fin (k+1) → ℕ → Bool) => f i (u i)
  have mx (i) : Measurable (X i) := (mf i).comp (measurable_pi_apply i)
  let Q := allCoins (k := k)
  have ind : iIndepFun X Q := by
    change iIndepFun X (Measure.pi _)
    rw [← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (fun i => mf i)
  let F := fun u => ∑ i,X i u
  have mF : Measurable F := univ.measurable_fun_sum (fun i _ => mx i)
  change ‖charFun (Q.map ((·+fixedOffset C P e) ∘ F)) t‖=_
  rw [← Measure.map_map (by fun_prop) mF,charFun_map_add_const,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    (ind.restrict univ).charFun_map_fun_finsetSum_eq_prod (fun i _ => (mx i).aemeasurable),Finset.prod_apply,norm_prod]
  apply prod_congr rfl
  intro i _
  have ev := (measurePreserving_eval (fun _ : Fin (k+1) => coins) i).map_eq
  have sep : Q.map (X i)=coins.map (f i) := by rw [← ev,Measure.map_map (mf i) (measurable_pi_apply i)]; rfl
  rw [sep,show f i=(fun x : ℝ => levelCoeff C P e i*x) ∘ binary (amplitudes (C i).sys (P i).rule) from rfl,
    ← Measure.map_map (by fun_prop) (measurable_binary _),charFun_map_mul]
  rfl

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.affine_convolution
#print axioms BanajiYu.Signed.RealClock.noise_modulus
