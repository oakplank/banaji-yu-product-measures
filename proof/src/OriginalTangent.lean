import PhysicalPrefixGeometry
import LogLinearization

/-! At every private physical prefix the tangent to the sum of logarithms
is a translate of the actual calibrated tail. -/
namespace BanajiYu.Signed.RealClock
open Set Finset MeasureTheory ProbabilityTheory Prefix Coding Thin Chart Bands
open scoped ENNReal BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C)

def coordBudget := 1+∑ i, (Real.exp (maxRoof (C i).sys n)+|(C i).sys.lo|+|(C i).sys.hi|)
theorem coordBudget_one : 1≤coordBudget C := by
  unfold coordBudget
  linarith [sum_nonneg (s := univ) (f := fun i => Real.exp (maxRoof (C i).sys n)+|(C i).sys.lo|+|(C i).sys.hi|) (by intro i _; positivity)]
theorem coord_budgets (i : Fin (k+1)) : Real.exp (maxRoof (C i).sys n)≤coordBudget C ∧
    |(C i).sys.lo|+|(C i).sys.hi|≤coordBudget C := by
  have h : Real.exp (maxRoof (C i).sys n)+|(C i).sys.lo|+|(C i).sys.hi|≤
      ∑ a, (Real.exp (maxRoof (C a).sys n)+|(C a).sys.lo|+|(C a).sys.hi|) :=
    single_le_sum (f := fun a => Real.exp (maxRoof (C a).sys n)+|(C a).sys.lo|+|(C a).sys.hi|) (fun a _ => by positivity) (mem_univ i)
  dsimp [coordBudget]
  constructor <;> linarith [abs_nonneg (C i).sys.lo,abs_nonneg (C i).sys.hi,Real.exp_pos (maxRoof (C i).sys n)]

def lowerPoint (i : Fin (k+1)) := (C i).sys.lo
abbrev rawCuts (N j : ℕ) := macroCut C τ P N j
abbrev addresses (N j : ℕ) := (i : Fin (k+1)) → PrefixAt C (rawCuts C τ P N j) i
abbrev place (N j : ℕ) := placeAddress C (pathStreams C P) (rawCuts C τ P N j)
abbrev center (N j : ℕ) (v : addresses C τ P N j) := place C τ P N j v (lowerPoint C)

theorem place_diff (N j : ℕ) (v : addresses C τ P N j) (x : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    place C τ P N j v x i-center C τ P N j v i=weight (P i) (rawCuts C τ P N j i)*(x i-lowerPoint C i) := by
  change (addressMap _ _ _ _ _ _).eval _-(addressMap _ _ _ _ _ _).eval _=_
  simp only [Aff.eval,add_sub_add_left_eq_sub,← mul_sub]
  exact congrArg (fun a => a*(x i-lowerPoint C i)) (Coding.address_scale (C i).sys (C i).q n (P i) _ (v i))

theorem all_tail_hulls (G : ∀ i,SwapGeometry (C i).sys n) :
    ∀ᵐ x ∂inputProducts C (pathStreams C P),∀ i,x i∈Icc (C i).sys.lo (C i).sys.hi := by
  apply ae_all_iff.mpr
  intro i
  have proj := measurePreserving_eval (fun i => conditional (C i).sys (C i).q n (P i).rule) i
  exact proj.quasiMeasurePreserving.ae (conditional_hull C P i (G i))

include hτ in
theorem place_close (N j : ℕ) (v : addresses C τ P N j) (x : Fin (k+1) → ℝ) (h : ∀ i,x i∈Icc (C i).sys.lo (C i).sys.hi) (i : Fin (k+1)) :
    |place C τ P N j v x i-center C τ P N j v i|≤Real.exp (-(macroTime τ N j))*coordBudget C^2 := by
  let t := macroTime τ N j
  have zero := macroTime_nonneg τ hτ N j
  have coord := coord_budgets C i
  have dx : |x i-lowerPoint C i|≤coordBudget C := by
    change |x i-(C i).sys.lo|≤coordBudget C
    rw [abs_of_nonneg (sub_nonneg.mpr (h i).1)]
    linarith [(h i).2,le_abs_self (C i).sys.hi,neg_abs_le (C i).sys.lo]
  rw [place_diff,show weight (P i) (rawCuts C τ P N j i)=_ from multiplier_scale (P i) t zero,abs_mul,abs_mul,
    abs_of_pos (Real.exp_pos _),mul_assoc,pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((multiplier_bounds (P i) t zero).2.trans coord.1) dx (abs_nonneg _) ((Real.exp_pos _).le.trans coord.1)) (Real.exp_pos _).le

def slopeAt (N j : ℕ) (v : addresses C τ P N j) (i : Fin (k+1)) := initialScale (P i)*(center C τ P N j v i)⁻¹

theorem tangent_rescale (N j : ℕ) (v : addresses C τ P N j) (x : Fin (k+1) → ℝ) :
    let y := center C τ P N j v
    let Q := windowStart C τ hτ N P j 0
    let L := linearTail C Q (slopeAt C τ P N j v)
    let H := Real.exp (-(macroTime τ N j))
    logTangent y (place C τ P N j v x)=H*L x+(sumLog y-H*L (lowerPoint C)) := by
  let H := Real.exp (-(macroTime τ N j))
  let y := center C τ P N j v
  let Q := windowStart C τ hτ N P j 0
  let a := levelCoeff C Q (slopeAt C τ P N j v)
  have one (i : Fin (k+1)) : (place C τ P N j v x i-y i)/y i=H*a i*x i-H*a i*lowerPoint C i := by
    change (place C τ P N j v x i-center C τ P N j v i)/center C τ P N j v i=_
    rw [place_diff,div_eq_mul_inv,mul_right_comm,macro_gradient C τ hτ P N j]
    change H*a i*(x i-lowerPoint C i)=_
    ring
  change sumLog y+(∑ i,(place C τ P N j v x i-y i)/y i)=H*(∑ i,a i*x i)+(sumLog y-H*(∑ i,a i*lowerPoint C i))
  simp only [one,sum_sub_distrib,mul_sum,mul_assoc]
  ring
end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.all_tail_hulls
#print axioms BanajiYu.Signed.RealClock.place_close
#print axioms BanajiYu.Signed.RealClock.tangent_rescale
