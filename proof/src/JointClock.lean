import ClockTrips
import OriginalTick

/-! Concrete finite sampled kernels of full groups of signed lattice clocks,
on their communicating class. A single stride works for every fresh rule
tuple, with the original raw word probabilities. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory Markov Prefix
open scoped ENNReal BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,MeasurableSpace (R i)]
    [∀ i,MeasurableSingletonClass (R i)] [∀ i,DecidableEq (R i)]

def groupStride (L : ∀ i,R i → ℕ) := ∏ i, ∏ r,2*L i r
def groupStep (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (flip : ∀ i,R i → Bool) (p : ℕ)
    (x y : (i : I) → Slot (L i)) := ∏ i,iterate (matrix (Q i) (L i) (flip i)) p (x i) (y i)
def groupWeights (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (x : (i : I) → Slot (L i)) :=
  ∏ i,weights (Q i) (L i) (x i)

theorem group_rows (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0 < L i r)
    (flip : ∀ i,R i → Bool) (p : ℕ) (x : ∀ i,Slot (L i)) : (∑ y,groupStep Q L flip p x y) = 1 := by
  unfold groupStep
  rw [← Fintype.prod_sum]
  simp only [iterate_rows _ (matrix_rows _ _ (hp _) _),prod_const_one]

theorem group_stationary (Q : ∀ i,PMF (R i)) (L : ∀ i,R i → ℕ) (hp : ∀ i r,0 < L i r)
    (flip : ∀ i,R i → Bool) (p : ℕ) (y : ∀ i,Slot (L i)) :
    (∑ x,groupWeights Q L x*groupStep Q L flip p x y) = groupWeights Q L y := by
  unfold groupStep groupWeights
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : Slot (L i)) => weights (Q i) (L i) x *
    iterate (matrix (Q i) (L i) (flip i)) p x (y i))]
  exact prod_congr rfl fun i _ => iterate_preserves _ _ (matrix_stationary (Q i) (L i) (hp i) (flip i)) _ _

theorem natural_group_buffer (Q : ∀ i,PMF (R i)) (hq : ∀ i r,0<Q i r)
    (L : ∀ i,R i → ℕ) (hp : ∀ i r,0 < L i r) (flip : ∀ i,R i → Bool) (origin : ∀ i,R i) :
    let p := groupStride L
    let K := groupStep Q L flip p
    let enter := fun (r : ∀ i,R i) (i : I) => freshSlot (hp i) (r i) false
    0 < p ∧ (∀ r t,0 < K (enter r) (enter t)) ∧
      ∃ N : ℕ, ∀ x, Reach K (enter origin) x → ∀ y, Reach K (enter origin) y → 0 < iterate K N x y := by
  let p := groupStride L
  let K := groupStep Q L flip p
  let enter := fun (r : ∀ i,R i) (i : I) => freshSlot (hp i) (r i) false
  have pos : 0 < p := prod_pos fun i _ => prod_pos fun r _ => Nat.mul_pos (by decide) (hp i r)
  have covers (i r) : 2*L i r ∣ p := dvd_trans (dvd_prod_of_mem (fun t => 2*L i t) (mem_univ r))
    (dvd_prod_of_mem (fun j => ∏ t,2*L j t) (mem_univ i))
  have link (r t) : 0 < K (enter r) (enter t) := prod_pos fun i _ =>
    fresh_stride (Q i) (hq i) (L i) (hp i) (flip i) p pos (covers i) (r i) (t i) false
  have positive (u) : 0 < groupWeights Q L u := prod_pos fun i _ => weight_positive (Q i) (hq i) (L i) (hp i) (u i)
  have hn (x y) : 0 ≤ K x y := prod_nonneg fun i _ => iterate_nonnegative _ (fun _ _ => measureReal_nonneg) _ (x i) (y i)
  exact ⟨pos,link,common_buffer K (groupWeights Q L) positive hn (group_rows Q L hp flip p)
    (group_stationary Q L hp flip p) (enter origin) (link origin origin)⟩

theorem raw_positive {J : Type*} [Fintype J] (p : PMF J) (positive : ∀ j,0 < p j)
    (n : ℕ) (r : Rule J n) : 0 < rawRuleLaw p n r := by
  classical
  have word (k : ℕ) (w : Word J k) : w ∈ (iidWord p k).support := by
    rw [← PMF.apply_pos_iff,iidWord,wordLaw_apply]
    exact pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => (positive (w i)).ne')
  apply (PMF.apply_pos_iff _ _).mpr
  rw [rawRuleLaw,PMF.mem_support_bind_iff]
  exact ⟨r.thin,word _ _,(PMF.mem_support_map_iff _ _ _).mpr ⟨r.thick,word _ _,rfl⟩⟩

local instance {J : Type*} {n : ℕ} : DecidableEq (Rule J n) := Classical.decEq _

/-- The transition positivity uses the original, fully weighted finite
presentations. No sign or parity constraint from other cyclic classes is added. -/
theorem original_group_buffer {k : ℕ} {g : ℝ} {μ : Fin (k+1) → Measure ℝ}
    (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ)
    (origin : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n) :
    let V := presented A n
    let Q := fun i => rawRuleLaw (symbolLaw (A i)) n
    let L : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → ℕ := fun i => (V i).lattice.ticks
    let flip : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → Bool := fun i => turn (S := (V i).sys)
    ∃ p : ℕ, 0 < p ∧
      let K := groupStep Q L flip p
      let enter := fun (r : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n) i => freshSlot (V i).lattice.pos (r i) false
      (∀ r t,0 < K (enter r) (enter t)) ∧ ∃ N : ℕ, ∀ x, Reach K (enter origin) x →
        ∀ y, Reach K (enter origin) y → 0 < iterate K N x y := by
  classical
  let V := presented A n
  let Q := fun i => rawRuleLaw (symbolLaw (A i)) n
  let L : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → ℕ := fun i => (V i).lattice.ticks
  let flip : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → Bool := fun i => turn (S := (V i).sys)
  have hq (i r) : 0 < Q i r := raw_positive (symbolLaw (A i))
    (fun j => ENNReal.coe_pos.mpr ((A i).positive j)) n r
  exact ⟨groupStride L,natural_group_buffer Q hq L (fun i => (V i).lattice.pos) flip origin⟩

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.group_rows
#print axioms BanajiYu.Signed.Tick.group_stationary
#print axioms BanajiYu.Signed.Tick.natural_group_buffer
#print axioms BanajiYu.Signed.Tick.original_group_buffer
#print axioms BanajiYu.Signed.Tick.raw_positive
