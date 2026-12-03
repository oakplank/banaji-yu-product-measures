import RealReward

/-! The frequency and duration inputs for the physical reward limit follow
from freshly sampled original word rules. Initial rule, sign and age are free. -/
namespace BanajiYu.Signed.RealClock
open Finset MeasureTheory ProbabilityTheory Prefix Filter Stationary
open scoped ENNReal Topology BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n)
abbrev Rules := (i : Fin k) → Rule (Fin (C i).size) n
abbrev Weights := (i : Fin k) → PMF (Fin (C i).size)
variable (p : Weights C)

def originalRule (i : Fin k) := (rawRuleLaw (p i) n).toMeasure
instance (i : Fin k) : IsProbabilityMeasure (originalRule C p i) := PMF.toMeasure.isProbabilityMeasure _
def originalDraws : Measure (ℕ → Rules C) := Measure.infinitePi (fun _ : ℕ => Measure.pi (originalRule C p))
instance : IsProbabilityMeasure (originalDraws C p) := by unfold originalDraws; infer_instance

def withFuture (initial : Paths C) (u : ℕ → Rules C) : Paths C := fun i =>
  { rule := fun r => Nat.casesOn r ((initial i).rule 0) (fun j => u j i)
    age := (initial i).age
    age_nonneg := (initial i).age_nonneg
    inside := (initial i).inside
    reflected := (initial i).reflected }

def meanRoof (i : Fin k) := ∫ R,roof (C i).sys R ∂originalRule C p i
def meanReward (i : Fin k) := ∫ R,reward C i R ∂originalRule C p i
def originalRate := ∑ i,meanReward C p i/meanRoof C p i

theorem meanRoof_pos (i : Fin k) : 0 < meanRoof C p i := by
  rw [meanRoof,integral_pos_iff_support_of_nonneg (fun R => (roof_pos (C i).sys R).le)
    (Integrable.of_finite (μ := originalRule C p i))]
  have all : Function.support (roof (C i).sys (n := n)) = Set.univ :=
    Set.eq_univ_of_forall (fun R => (roof_pos (C i).sys R).ne')
  simp [all]

private theorem eval_preserving (i : Fin k) (j : ℕ) :
    MeasurePreserving (fun u : ℕ → Rules C => u j i) (originalDraws C p) (originalRule C p i) :=
  (measurePreserving_eval (originalRule C p) i).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.pi (originalRule C p)) j)

theorem original_observable (initial : Paths C) (i : Fin k) (f : Rule (Fin (C i).size) n → ℝ) :
    ∀ᵐ u ∂originalDraws C p,Tendsto (fun m : ℕ => cumulative (fun r => f (((withFuture C initial u) i).rule r)) m/m)
      atTop (𝓝 (∫ R,f R ∂originalRule C p i)) := by
  have fresh := freshTail_of_rules (μ := originalDraws C p)
    (fun r u => ((withFuture C initial u) i).rule r) f (by
      intro j l ne
      have allIndep := iIndepFun_infinitePi (P := fun _ : ℕ => Measure.pi (originalRule C p))
        (X := fun _ (x : Rules C) => x i) (fun _ => measurable_pi_apply i)
      exact allIndep.indepFun ne) (fun j =>
      ⟨(eval_preserving C p i j).aemeasurable,(eval_preserving C p i 0).aemeasurable,
        (eval_preserving C p i j).map_eq.trans (eval_preserving C p i 0).map_eq.symm⟩)
  have eqn : (∫ u,f (u 0 i) ∂originalDraws C p) = ∫ R,f R ∂originalRule C p i := by
    rw [← (eval_preserving C p i 0).map_eq,integral_map (eval_preserving C p i 0).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable]
  rw [← eqn]
  exact fresh.ae_mean

def Typical (w : Paths C) : Prop :=
  (∀ i,Tendsto (fun m : ℕ => elapsed (w i) m/m) atTop (𝓝 (meanRoof C p i))) ∧
  (∀ i,Tendsto (fun m : ℕ => cumulative (fun r => reward C i ((w i).rule r)) m/m) atTop (𝓝 (meanReward C p i)))

theorem original_typical (initial : Paths C) : ∀ᵐ u ∂originalDraws C p,Typical C p (withFuture C initial u) :=
  (ae_all_iff.mpr fun i => original_observable C p initial i (roof (C i).sys)).and
    (ae_all_iff.mpr fun i => original_observable C p initial i (reward C i))

theorem original_reward_limit (initial : Paths C) (τ : ℝ) (hτ : 0<τ) :
    ∀ᵐ u ∂originalDraws C p,Tendsto (fun m : ℕ => cumulative (fun j =>
      nats (shapeLaw C τ (shapeAt C τ hτ.le (withFuture C initial u) j))) m/m) atTop (𝓝 (τ*originalRate C p)) :=
  (original_typical C p initial).mono fun u hu =>
    shape_reward_limit C τ hτ (withFuture C initial u) _ _ (meanRoof_pos C p) hu.1 hu.2

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_typical
#print axioms BanajiYu.Signed.RealClock.original_reward_limit
