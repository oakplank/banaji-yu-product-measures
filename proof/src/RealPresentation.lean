import RawAverages
import BranchRate
import RealCalibration

/-! The clock uses the same similarity maps and the same positive symbol
weights as the original measure in Conjecture 4.6. -/
namespace BanajiYu.Signed.RealClock
open Finset Filter MeasureTheory ProbabilityTheory Prefix Threshold
open scoped Topology BigOperators ENNReal NNReal
noncomputable section

structure Presentation (μ : Measure ℝ) where
  sys : Similarities
  w : Fin sys.count → ℝ≥0
  positive : ∀ i,0<w i
  total : ∑ i,w i=1
  prob : IsProbabilityMeasure μ
  invariant : μ=∑ i,(w i:ℝ≥0∞) • μ.map (sys.act i)

theorem present {μ : Measure ℝ} (hm : SelfSimilarLaw μ) : Nonempty (Presentation μ) := by
  obtain ⟨pr,S,w,hp,ht,eqn⟩ := hm
  exact ⟨⟨S,w,hp,ht,pr,eqn⟩⟩

theorem Presentation.selfSimilar {μ : Measure ℝ} (A : Presentation μ) : SelfSimilarLaw μ :=
  ⟨A.prob,A.sys,A.w,A.positive,A.total,A.invariant⟩

def Presentation.symbols {μ : Measure ℝ} (A : Presentation μ) : PMF (Fin A.sys.count) :=
  PMF.ofFintype (fun i => (A.w i:ℝ≥0∞)) (by exact_mod_cast A.total)

theorem Presentation.symbols_stationary {μ : Measure ℝ} (A : Presentation μ) :
    μ=∑ i,A.symbols i • μ.map ((systemOf A.sys).map i).eval := by
  apply A.invariant.trans
  apply sum_congr rfl
  intro i _
  have eqn : A.sys.act i=((systemOf A.sys).map i).eval := by
    funext x
    change A.sys.slope i*x+A.sys.offset i=A.sys.offset i+A.sys.slope i*x
    ring
  rw [eqn]
  rfl

variable {k : ℕ} {μ : Fin k → Measure ℝ} (A : ∀ i,Presentation (μ i))
def coordinates (n : ℕ) (i : Fin k) := coordinateOf (A i).sys n
def weights (n : ℕ) : Weights (coordinates A n) := fun i => (A i).symbols
def presentedRate (n : ℕ) := originalRate (coordinates A n) (weights A n)

theorem mean_roof_formula (n : ℕ) (i : Fin k) :
    meanRoof (coordinates A n) (weights A n) i = ((n:ℝ)+2)*meanLength (systemOf (A i).sys) (A i).symbols :=
  raw_roof_mean (systemOf (A i).sys) (A i).symbols n

theorem mean_reward_formula (n : ℕ) (i : Fin k) (t : Word (Fin (A i).sys.count) 2) :
    meanReward (coordinates A n) (weights A n) i =
      branchMean (systemOf (A i).sys) (A i).symbols (coordinates A n i).q t n := by
  let C := coordinates A n
  let p := (A i).symbols
  let f : Rule (Fin (A i).sys.count) n → ℝ := fun R => reward C i R
  change (∫ R,f R ∂(rawRuleLaw p n).toMeasure) = _
  rw [raw_mean p n f]
  change (∑ v : Word (Fin (A i).sys.count) 2,(iidWord p 2 v).toReal*
    branchMean (systemOf (A i).sys) p (C i).q t n)=_
  rw [← sum_mul,total_real,one_mul]

theorem original_coordinate_branch (i : Fin k) {d : ℝ} (hd : 0≤d) (corr : d<lowerCorrelationDimension (μ i)) :
    ∀ᶠ n : ℕ in atTop,d < meanReward (coordinates A n) (weights A n) i / meanRoof (coordinates A n) (weights A n) i := by
  let S := (A i).sys
  let p := (A i).symbols
  let q := ⌈2*radius S+4⌉₊
  have hq : 0<q := Nat.ceil_pos.mpr (by linarith [radius_pos S])
  let prob := (A i).prob
  obtain ⟨B,hB,bounded⟩ := bounded_of_selfSimilarLaw (μ i) (A i).selfSimilar
  have high := original_branch_rate (systemOf S) p q hq (μ i) (A i).symbols_stationary hB.le bounded hd corr
  let t : Word (Fin (A i).sys.count) 2 := fun _ => Classical.choose p.support_nonempty
  filter_upwards [high] with n hn
  rw [mean_reward_formula A n i t,mean_roof_formula]
  exact hn t

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.present
#print axioms BanajiYu.Signed.RealClock.original_coordinate_branch
