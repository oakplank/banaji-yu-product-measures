import TickCoding
import ObservedReward

/-! The scalar alphabet of a retained physical payload consists of its
original independent thick words at their actual retirement ticks. -/
namespace BanajiYu.Signed.Tick.Payload
open Finset MeasureTheory ProbabilityTheory Prefix Letters Trace Markov Mark Stage Extraction Reward
open scoped ENNReal BigOperators
noncomputable section
variable {k n : ℕ} {g : ℝ} (C : Fin k → Coordinate n g)

abbrev lengths := fun i => (C i).lattice.ticks
abbrev Raw (d : ℕ) := GHistory (lengths C) d
abbrev atTick {d : ℕ} (h : Raw C d) (j : Fin d) : GroupState C := fun i => (h i).1 j
abbrev Alphabet {d : ℕ} (h : Raw C d) := (j : Fin d) → GroupPick C (atTick C h j)

def weights {d : ℕ} (h : Raw C d) : PMF (Alphabet C h) := wordLaw (fun j => groupLaw C (atTick C h j))

def scalar (e : Fin k → ℝ) (β : ℝ) (buffer : ℕ) {d : ℕ} (h : Raw C d) (w : Alphabet C h) :=
  β ^ buffer * ∑ j : Fin d, β ^ j.val * groupDigit C e (atTick C h j) (w j)

def fiberReward (i : Fin k) (r : Rule (Fin (C i).size) n) : ℝ := Real.log (Fintype.card (Choice (C i).sys (C i).q r))

theorem nats_weights {d : ℕ} (h : Raw C d) : nats (weights C h) = rewardSum (lengths C) (fiberReward C) h := by
  rw [weights,nats_wordLaw]
  simp_rw [groupLaw,nats_wordLaw,Letters.entropy]
  rw [sum_comm]
  rfl

local instance {J : Type*} {t : ℕ} : DecidableEq (Rule J t) := Classical.decEq _
theorem tagged_payload_entropy (Q : (i : Fin k) → PMF (Rule (Fin (C i).size) n)) (hq : ∀ i r,0<Q i r)
    (p : ℕ) (hub : GroupState C) (m : ℕ) (a : ℝ≥0∞) (ha : a ≤ 1) :
    let L := lengths C
    let hp := fun i => (C i).lattice.pos
    let flip : (i : Fin k) → Rule (Fin (C i).size) n → Bool := fun i => turn (S := (C i).sys)
    let ρ := (classPMF (groupStep Q L flip p) hub (groupWeights Q L) (positive_weights Q L hp hq)).toMeasure
    let B := Stage.law Q L hp flip p hub (m*p) (entire Q L flip p hub)
    let π := observed ρ B
    (∑ z : Option (Raw C (m*p)),(tagLaw π a ha z).toReal*nats (letterLaw (weights C) z)) =
      a.toReal*(((m*p:ℕ):ℝ)*groupRate Q L (fiberReward C)) :=
  label_entropy _ _ _ _ _ hq _ _ _ (weights C) (nats_weights C) a ha

end
end BanajiYu.Signed.Tick.Payload

#print axioms BanajiYu.Signed.Tick.Payload.nats_weights
#print axioms BanajiYu.Signed.Tick.Payload.tagged_payload_entropy
