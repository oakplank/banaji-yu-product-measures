import ClassMinorant
import JointClock

/-! The physical group's own sampled transition dominates any requested
fraction below one of its conditional stationary weights. Fresh positive
entrances retain exactly their original relative rule probabilities. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory Markov Prefix
open scoped ENNReal BigOperators
noncomputable section

theorem fresh_weight {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (Q : PMF R) (L : R → ℕ) (hp : ∀ r,0<L r) (r : R) :
    weights Q L (freshSlot hp r false) = (stationary Q L).real (fresh Set.univ)*(Q r).toReal := by
  have E : {embed (freshSlot hp r false)} = fresh ({r} : Set R) := by
    ext x
    rcases x with ⟨t,i,b⟩
    simp [fresh,embed,freshSlot]
  unfold weights Measure.real
  rw [E,stationary_fresh Q L hp,PMF.toMeasure_apply_singleton Q r (measurableSet_singleton r),ENNReal.toReal_mul]

variable {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i,Fintype (R i)] [∀ i,MeasurableSpace (R i)]
    [∀ i,MeasurableSingletonClass (R i)] [∀ i,DecidableEq (R i)]

theorem group_class_buffer (Q : ∀ i,PMF (R i)) (hq : ∀ i r,0<Q i r)
    (L : ∀ i,R i → ℕ) (hp : ∀ i r,0 < L i r) (flip : ∀ i,R i → Bool) (origin : ∀ i,R i) :
    let p := groupStride L
    let K := groupStep Q L flip p
    let enter := fun (r : ∀ i,R i) (i : I) => freshSlot (hp i) (r i) false
    let C := classSet K (enter origin)
    0 < p ∧ (∀ r,enter r ∈ C) ∧
      (∃ c : ℝ, 0<c ∧ ∀ r (hr : enter r ∈ C),
        classWeight K (enter origin) (groupWeights Q L) ⟨enter r,hr⟩ = c*∏ i,(Q i (r i)).toReal) ∧
      ∀ ε : ℝ,0<ε → ∃ n : ℕ, ∀ s t : C,
        (1-ε)*classWeight K (enter origin) (groupWeights Q L) t ≤ iterate K n s.val t.val := by
  let p := groupStride L
  let K := groupStep Q L flip p
  let enter := fun (r : ∀ i,R i) (i : I) => freshSlot (hp i) (r i) false
  let C := classSet K (enter origin)
  have ⟨pp,links,_⟩ := natural_group_buffer Q hq L hp flip origin
  have freshIn (r) : enter r ∈ C := by
    have reach : Reach K (enter origin) (enter r) := Relation.ReflTransGen.single (links origin r)
    simpa only [C,classSet,mem_filter,mem_univ,true_and] using reach
  have hn (x y) : 0 ≤ K x y := prod_nonneg fun i _ => iterate_nonnegative _ (fun _ _ => measureReal_nonneg) _ (x i) (y i)
  have pos (u) : 0 < groupWeights Q L u := prod_pos fun i _ => weight_positive (Q i) (hq i) (L i) (hp i) (u i)
  let scale := ∏ i,(stationary (Q i) (L i)).real (fresh Set.univ)
  let total := ∑ x ∈ C,groupWeights Q L x
  have scaleP : 0 < scale := by
    apply prod_pos
    intro i _
    let inst := stationary_prob (Q i) (L i) (hp i)
    exact ENNReal.toReal_pos (stationary_fresh_pos _ _ (hp i)).ne' (measure_ne_top _ _)
  have totalP : 0 < total := (pos (enter origin)).trans_le (single_le_sum (fun x _ => (pos x).le) (freshIn origin))
  refine ⟨pp,freshIn,⟨scale/total,div_pos scaleP totalP,?_⟩,?_⟩
  · intro r hr
    change (∏ i,weights (Q i) (L i) (freshSlot (hp i) (r i) false))/total = _
    simp_rw [fresh_weight]
    rw [prod_mul_distrib]
    change (scale * _)/total = _
    ring
  · intro ε he
    obtain ⟨n,hnn⟩ := buffered_class_weight K (enter origin) _ pos hn (group_rows Q L hp flip p)
      (group_stationary Q L hp flip p) (links origin origin) he
    exact ⟨n,fun s t => (hnn s t).trans_eq (class_iterate K (enter origin) hn n s t)⟩

local instance {J : Type*} {n : ℕ} : DecidableEq (Rule J n) := Classical.decEq _

theorem original_class_buffer {k : ℕ} {g : ℝ} {μ : Fin (k+1) → Measure ℝ}
    (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ)
    (origin : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n) :
    let V := presented A n
    let Q := fun i => rawRuleLaw (symbolLaw (A i)) n
    let L : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → ℕ := fun i => (V i).lattice.ticks
    let flip : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n → Bool := fun i => turn (S := (V i).sys)
    let p := groupStride L
    let K := groupStep Q L flip p
    let enter := fun (r : (i : Fin (k+1)) → Rule (Fin (A i).sys.count) n) i => freshSlot (V i).lattice.pos (r i) false
    let C := classSet K (enter origin)
    0 < p ∧ (∀ r,enter r ∈ C) ∧
      (∃ c : ℝ,0<c ∧ ∀ r (hr : enter r ∈ C), classWeight K (enter origin) (groupWeights Q L) ⟨enter r,hr⟩ =
         c*∏ i,(Q i (r i)).toReal) ∧ ∀ ε : ℝ,0<ε → ∃ b : ℕ,∀ s t : C,
         (1-ε)*classWeight K (enter origin) (groupWeights Q L) t ≤ iterate K b s.val t.val := by
  exact group_class_buffer _ (fun i => raw_positive (symbolLaw (A i))
    (fun j => ENNReal.coe_pos.mpr ((A i).positive j)) n)
    _ (fun i => ((presented A n) i).lattice.pos) _ origin

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.fresh_weight
#print axioms BanajiYu.Signed.Tick.group_class_buffer
#print axioms BanajiYu.Signed.Tick.original_class_buffer
