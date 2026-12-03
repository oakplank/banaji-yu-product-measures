import PhysicalGap
import FiberLaw
import Mathlib.Probability.Independence.InfinitePi

/-! Instantiate the pinned fine-entropy limit on independent fresh raw blocks.
The initial age, orientation and rule can be chosen arbitrarily within their range.
Only the labels affect the thick law. -/
namespace BanajiYu.Signed
open Finset Set Filter MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

instance {ι : Type*} {n : ℕ} : MeasurableSpace (Rule ι n) := ⊤
instance {ι : Type*} {n : ℕ} : MeasurableSingletonClass (Rule ι n) := ⟨fun _ => trivial⟩

variable {k n : ℕ} {g : ℝ} (V : Fin (k+1) → Coordinate n g)
abbrev Bundle := (i : Fin (k+1)) → Rule (Fin (V i).size) n
abbrev Weights := (i : Fin (k+1)) → PMF (Fin (V i).size)
variable (wgt : Weights V)

def ruleLaw (i : Fin (k+1)) := (rawRuleLaw (wgt i) n).toMeasure
instance (i) : IsProbabilityMeasure (ruleLaw V wgt i) := PMF.toMeasure.isProbabilityMeasure _

def draws : Measure (ℕ → Bundle V) := Measure.infinitePi (fun _ : ℕ => Measure.pi (ruleLaw V wgt))
instance : IsProbabilityMeasure (draws V wgt) := by unfold draws; infer_instance

def fromDraws (initial : Paths V) (ω : ℕ → Bundle V) : Paths V := fun i =>
  { rule := fun r => Nat.casesOn r ((initial i).rule 0) (fun j => ω j i)
    age := (initial i).age
    inside := (initial i).inside
    reflected := (initial i).reflected }

def branch (i : Fin (k+1)) (R : Rule (Fin (V i).size) n) :=
  Real.log (Fintype.card (Choice (V i).sys (V i).q R))

def lengthTime (i : Fin (k+1)) (R : Rule (Fin (V i).size) n) :=
  ((V i).lattice.ticks R : ℝ)*g

def probabilities (P : Paths V) (i : Fin (k+1)) (r : ℕ) : PMF (Letter V P i r) :=
  choiceLaw (V i).sys (V i).q ((P i).rule r)

def rate := ∑ i, (∫ R, branch V i R ∂ruleLaw V wgt i) /
  (∫ R, lengthTime V i R ∂ruleLaw V wgt i)

private theorem evalLaw (i : Fin (k+1)) (j : ℕ) :
    MeasurePreserving (fun ω : ℕ → Bundle V => ω j i) (draws V wgt) (ruleLaw V wgt i) :=
  (measurePreserving_eval (ruleLaw V wgt) i).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.pi (ruleLaw V wgt)) j)

private theorem fresh (initial : Paths V) (i : Fin (k+1))
    (f : Rule (Fin (V i).size) n → ℝ) :
    Prefix.FreshTail (draws V wgt) (fun r ω => f (((fromDraws V initial ω) i).rule r)) := by
  apply Prefix.freshTail_of_rules (fun r ω => ((fromDraws V initial ω) i).rule r)
  · intro j l hjl
    have allIndep := iIndepFun_infinitePi (P := fun _ : ℕ => Measure.pi (ruleLaw V wgt))
      (X := fun _ (x : Bundle V) => x i) (fun _ => measurable_pi_apply i)
    exact allIndep.indepFun hjl
  · intro j
    exact ⟨(evalLaw V wgt i j).aemeasurable,(evalLaw V wgt i 0).aemeasurable,
      (evalLaw V wgt i j).map_eq.trans (evalLaw V wgt i 0).map_eq.symm⟩

private theorem mean (i : Fin (k+1)) (f : Rule (Fin (V i).size) n → ℝ) :
    (∫ ω, f (ω 0 i) ∂draws V wgt) = ∫ R, f R ∂ruleLaw V wgt i := by
  rw [← (evalLaw V wgt i 0).map_eq,
    integral_map (evalLaw V wgt i 0).aemeasurable (measurable_of_finite f).aestronglyMeasurable]

/-- For almost every *original* reciprocal coefficient, the actual stopped fine
cell entropies approach the mean log branch count divided by physical time, summed
over the group. There is no separation, convergence or independence hypothesis
on the stride process. The fresh rule blocks use the specified symbol weights. -/
theorem physical_fine_limit (hg : 0 < g) (p : ℕ) (hp : 0 < p)
    (μ : Fin (k+1) → Measure ℝ) (hm : ∀ i, SelfSimilarLaw (μ i))
    (hpos : ∀ i, (μ i).support ⊆ Ioi 0) (hκ : ∀ i, 0 < lowerCorrelationDimension (μ i)) :
    ∃ D > (0:ℝ), ∀ᵐ x ∂Measure.pi μ, ∀ (initial : Paths V) (diam : ℝ) (_ : 1 ≤ diam)
      (q : ℕ) (_ : D / ((p:ℝ)*g) < ((q+1:ℕ):ℝ)), ∀ᵐ ω ∂draws V wgt,
      Tendsto (fun level : ℕ => Prefix.fineBits diam ((p:ℝ)*g) q
        (digit V (fromDraws V initial ω) p (fun i => (x i)⁻¹))
        (Prefix.strideLaw (cuts V (fromDraws V initial ω) p) (probabilities V (fromDraws V initial ω))) level / level)
        atTop (𝓝 (rate V wgt)) := by
  obtain ⟨D,hD,hgap⟩ := ae_physical_gap V hg p hp μ hm hpos hκ
  refine ⟨D,hD,?_⟩
  filter_upwards [hgap] with x hx
  intro initial diam hd q hq
  let P := fromDraws V initial
  let cap := ∑ i, ∑ R, lengthTime V i R
  have lp (i) (R : Rule (Fin (V i).size) n) : 0 < lengthTime V i R :=
    mul_pos (by exact_mod_cast (V i).lattice.pos R) hg
  have bounded i (R : Rule (Fin (V i).size) n) : lengthTime V i R ≤ cap :=
    (single_le_sum (fun R _ => (lp i R).le) (mem_univ R)).trans
      (single_le_sum (f := fun j => ∑ R, lengthTime V j R)
        (fun j _ => sum_nonneg (fun R _ => (lp j R).le)) (mem_univ i))
  have result := Prefix.ae_grouped_fine_entropy_limit (μ := draws V wgt)
    hd (mul_pos (by exact_mod_cast hp) hg) q hq (fun i => (x i)⁻¹)
    (fun ω i => ageTime (P ω i)) (fun ω => cuts V (P ω) p)
    (fun i r ω => duration (P ω i) r) cap (fun ω => probabilities V (P ω))
    (fun ω i r => translation (q := (V i).q) (P ω i) r)
    (fun i r ω => lp i _) (fun i r ω => bounded i _) (fun ω i => cut_zero _ _)
    (fun ω i => cut_mono _ _) (fun ω i => real_cut_spec _ hg p)
    (fun i => fresh V wgt initial i (lengthTime V i))
    (fun i => by
      simpa only [probabilities,nats_choiceLaw,branch,P] using fresh V wgt initial i (branch V i))
    (Eventually.of_forall fun ω => hx (P ω))
  have eqRate : (∑ i, (∫ ω, nats (probabilities V (P ω) i 1) ∂draws V wgt) /
      (∫ ω, duration (P ω i) 1 ∂draws V wgt)) = rate V wgt := by
    apply sum_congr rfl
    intro i _
    simp only [probabilities,nats_choiceLaw]
    change (∫ ω, branch V i (ω 0 i) ∂draws V wgt) / (∫ ω, lengthTime V i (ω 0 i) ∂draws V wgt) = _
    rw [mean,mean]
  rwa [eqRate] at result

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.physical_fine_limit

