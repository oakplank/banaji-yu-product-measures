import ProductCutLaw
import PhysicalAffineLaw
import PhysicalWindowSplit

/-! The normalized derivative at a stopped prefix carries the initial
clock calibration. Uniform bounds on its magnitude come from the finite
original roofs and hold for both signs. -/
namespace BanajiYu.Signed.RealClock
open Set Finset MeasureTheory ProbabilityTheory Coding Components Prefix Thin Chart
open scoped ENNReal BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] {S : System ι} {n : ℕ}

def initialScale (P : State S n) := sign P*Real.exp (-P.age)
def multiplier (P : State S n) (t : ℝ) (ht : 0≤t) := initialScale P*(sign (advance P t ht)*Real.exp (advance P t ht).age)

theorem multiplier_scale (P : State S n) (t : ℝ) (ht : 0≤t) :
    weight P (cut P t)=Real.exp (-t)*multiplier P t ht := by
  rw [Coding.calibrated_weight S n P t ht]
  exact mul_assoc .. 

theorem multiplier_bounds (P : State S n) (t : ℝ) (ht : 0≤t) :
    Real.exp (-(maxRoof S n))≤|multiplier P t ht| ∧ |multiplier P t ht|≤Real.exp (maxRoof S n) := by
  let Q := advance P t ht
  have a := P.inside.le.trans (roof_le_max S n (P.rule 0))
  have b := Q.inside.le.trans (roof_le_max S n (Q.rule 0))
  change _≤|sign P*Real.exp (-P.age)*(sign Q*Real.exp Q.age)| ∧ |sign P*Real.exp (-P.age)*(sign Q*Real.exp Q.age)|≤Real.exp (maxRoof S n)
  simp only [abs_mul,sign_abs,abs_of_pos (Real.exp_pos _),one_mul,← Real.exp_add,Real.exp_le_exp]
  constructor <;> linarith [P.age_nonneg,Q.age_nonneg]

variable {k : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C)

def macroTime (N j : ℕ) := ((N*j:ℕ):ℝ)*τ
include hτ in
theorem macroTime_nonneg (N j : ℕ) : 0≤ macroTime τ N j := mul_nonneg (Nat.cast_nonneg _) hτ.le

theorem macro_start (N j : ℕ) (i : Fin (k+1)) :
    windowStart C τ hτ N P j 0 i=advance (P i) (macroTime τ N j) (macroTime_nonneg τ hτ N j) := by
  change ((step C τ hτ.le)^[N])^[j+0] P i=_
  simp only [Nat.add_zero,← Function.iterate_mul]
  exact iterate_step C τ hτ.le (N*j) P i

def macroCut (N j : ℕ) (i : Fin (k+1)) := cut (P i) (macroTime τ N j)

theorem macro_shifted (N j : ℕ) : shiftedStreams C (pathStreams C P) (macroCut C τ P N j)=
    pathStreams C (windowStart C τ hτ N P j 0) := by
  funext i a
  change (P i).rule (a+cut (P i) (macroTime τ N j))= (windowStart C τ hτ N P j 0 i).rule a
  rw [macro_start]
  exact congrArg (P i).rule (Nat.add_comm ..)

theorem macro_gradient (N j : ℕ) (y : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    weight (P i) (macroCut C τ P N j i)*(y i)⁻¹=
      Real.exp (-(macroTime τ N j))*levelCoeff C (windowStart C τ hτ N P j 0)
        (fun a => initialScale (P a)*(y a)⁻¹) i := by
  rw [show weight (P i) (macroCut C τ P N j i)=_ from multiplier_scale (P i) _ (macroTime_nonneg τ hτ N j),
    levelCoeff,macro_start,multiplier]
  ring

theorem conditional_hull (i : Fin (k+1)) (G : SwapGeometry (C i).sys n) :
    ∀ᵐ x ∂conditional (C i).sys (C i).q n (P i).rule,x∈Icc (C i).sys.lo (C i).sys.hi := by
  apply (ae_map_iff (measurable_input_at _ _ _ _).aemeasurable measurableSet_Icc).mpr
  exact Filter.Eventually.of_forall fun z => input_mem _ _ _ G _ z

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.multiplier_bounds
#print axioms BanajiYu.Signed.RealClock.macro_shifted
#print axioms BanajiYu.Signed.RealClock.macro_gradient
#print axioms BanajiYu.Signed.RealClock.conditional_hull
