import ClassStage
import OriginalBuffer
import BufferedMacro

/-! For every physical lattice group, generate iid retained macroblocks
directly on its original rule sequences with an independent sequence of
tables. A retained label is the full tick history of its payload interval. -/
namespace BanajiYu.Signed.Tick.Extraction
open Finset MeasureTheory ProbabilityTheory Markov Mark Trace Stage Prefix
open scoped ENNReal BigOperators
noncomputable section
local instance (X : Type*) : MeasurableSpace (Option X) := ⊤
local instance (X : Type*) : MeasurableSingletonClass (Option X) := ⟨fun _ => trivial⟩
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,MeasurableSpace (R i)] [∀ i,MeasurableSingletonClass (R i)]
variable (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0<L i r) (flip : ∀ i,R i → Bool)

def entire (p : ℕ) (hub : GSlot L) {n : ℕ} (h : GHistory L n) :=
  (h,finish Q L flip p hub h)

abbrev originState (origin : ∀ i,R i) : GSlot L := fun i => freshSlot (hp i) (origin i) false

omit [DecidableEq I] [∀ i,DecidableEq (R i)] in
include hp in
theorem positive_weights (hq : ∀ i r,0<Q i r) (s : GSlot L) : 0 < groupWeights Q L s :=
  prod_pos fun i _ => weight_positive (Q i) (hq i) (L i) (hp i) (s i)

def Retained (hq : ∀ i r,0<Q i r) (origin : ∀ i,R i) (a : ℝ) (ha : a < 1) : Prop :=
  let p := groupStride L
  let K := groupStep Q L flip p
  let hub := originState L hp origin
  let ρ := (classPMF K hub (groupWeights Q L) (positive_weights Q L hp hq)).toMeasure
  ∃ b : ℕ,∀ ℓ : ℕ,
    let C0 := C Q L flip p hub
    let Y := GHistory L (ℓ*p)
    let B := law Q L hp flip p hub (ℓ*p) (entire Q L flip p hub)
    let π := observed ρ B
    let raw := (read Q L hp flip p hub (ℓ*p) (entire Q L flip p hub)) ∘
      (read Q L hp flip p hub (b*p) (finish Q L flip p hub))
    ∃ U : PMF (Table C0 Y),∀ s : C0,
      ((groupFuture Q).prod (future U)).map (fun wu => labels (emit raw) (s,wu)) =
        future (tagLaw π (ENNReal.ofReal a) (ENNReal.ofReal_le_one.mpr ha.le))

theorem clock_iid_extraction (hq : ∀ i r,0<Q i r) (origin : ∀ i,R i) (a : ℝ) (ha : 0 ≤ a) (hlt : a < 1) :
    Retained Q L hp flip hq origin a hlt := by
  let p := groupStride L
  let K := groupStep Q L flip p
  let hub := originState L hp origin
  let C0 := C Q L flip p hub
  let πc := classPMF K hub (groupWeights Q L) (positive_weights Q L hp hq)
  let ρ := πc.toMeasure
  obtain ⟨b,bd⟩ := (group_class_buffer Q hq L hp flip origin).2.2.2 (1-a) (sub_pos.mpr hlt)
  refine ⟨b,fun ℓ => ?_⟩
  let M := law Q L hp flip p hub (b*p) (finish Q L flip p hub)
  have dom (s : C0) : ENNReal.ofReal a • ρ ≤ M s := by
    apply atom_domination
    intro t
    have hb : a*classWeight K hub (groupWeights Q L) t ≤ iterate K b s.val t.val := by
      have hbd := bd s t
      change (1-(1-a))*classWeight K hub (groupWeights Q L) t ≤ iterate K b s.val t.val at hbd
      rwa [sub_sub_cancel] at hbd
    have estimate := hb.trans (buffer_atom Q L hp flip p hub b s t)
    calc
      (ENNReal.ofReal a • ρ) {t} = ENNReal.ofReal a*πc t := by
        rw [Measure.smul_apply,smul_eq_mul,show ρ = πc.toMeasure from rfl,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      _ = ENNReal.ofReal (a*classWeight K hub (groupWeights Q L) t) := (ENNReal.ofReal_mul ha).symm
      _ ≤ ENNReal.ofReal ((M s).real {t}) := ENNReal.ofReal_le_ofReal estimate
      _ = M s {t} := ENNReal.ofReal_toReal (measure_ne_top _ _)
  let tag := entire (n := ℓ*p) Q L flip p hub
  exact buffered_iid_labels (groupFuture Q)
    (read Q L hp flip p hub (b*p) (finish Q L flip p hub)) (measurable_read _ _ _ _ _ _ _ _) M
    (read_law _ _ _ _ _ _ _ _) (read Q L hp flip p hub (ℓ*p) tag) (measurable_read _ _ _ _ _ _ _ _)
    (law Q L hp flip p hub (ℓ*p) tag) (read_law _ _ _ _ _ _ _ _) ρ _ (ENNReal.ofReal_le_one.mpr hlt.le) dom

local instance {J : Type*} {n : ℕ} : DecidableEq (Rule J n) := Classical.decEq _

theorem original_iid_extraction {k : ℕ} {g : ℝ} {μ : Fin (k+1) → Measure ℝ}
    (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ)
    (origin : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n) (a : ℝ) (ha : 0 ≤ a) (hlt : a < 1) :
    let V := presented A n
    let Q := fun i => rawRuleLaw (symbolLaw (A i)) n
    let L : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → ℕ := fun i => (V i).lattice.ticks
    let hp := fun i => (V i).lattice.pos
    let flip : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → Bool := fun i => turn (S := (V i).sys)
    let hq := fun i => raw_positive (symbolLaw (A i)) (fun j => ENNReal.coe_pos.mpr ((A i).positive j)) n
    Retained Q L hp flip hq origin a hlt :=
  clock_iid_extraction _ _ _ _ _ origin a ha hlt

end
end BanajiYu.Signed.Tick.Extraction

#print axioms BanajiYu.Signed.Tick.Extraction.clock_iid_extraction
#print axioms BanajiYu.Signed.Tick.Extraction.original_iid_extraction
