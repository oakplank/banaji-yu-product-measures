import LabelStream
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Sample one independent finite table per macroblock. Reading its one
entry after seeing the true payload leaves the terminal state untouched.
Zero-probability payloads can stay in the original alphabet. -/
namespace BanajiYu.Signed.Mark
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {S Y : Type*} [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y]

abbrev Table (S Y : Type*) := S × Y → Bool

def coin (c : ℝ≥0∞) (h : c ≤ 1) : PMF Bool := PMF.ofFintype (fun b => if b then c else 1-c) (by
  simp [add_tsub_cancel_of_le h])

def tables (c : S × Y → ℝ≥0∞) (h : ∀ v,c v ≤ 1) : PMF (Table S Y) :=
  (Measure.pi fun v => (coin (c v) (h v)).toMeasure).toPMF

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem lookup (c : S × Y → ℝ≥0∞) (h : ∀ v,c v ≤ 1) (v : S × Y) :
    (tables c h).toMeasure {b | b v = true} = c v := by
  unfold tables
  rw [Measure.toPMF_toMeasure]
  have e := measurePreserving_eval (fun j => (coin (c j) (h j)).toMeasure) v
  change (Measure.pi fun j => (coin (c j) (h j)).toMeasure) ((fun b : Table S Y => b v) ⁻¹' ({true} : Set Bool)) = _
  rw [e.measure_preimage (measurableSet_singleton true).nullMeasurableSet,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

def payload (D : S → Measure (Y × S)) (s : S) (y : Y) := D s (Prod.fst ⁻¹' {y})
def chance (D : S → Measure (Y × S)) (π : PMF Y) (a : ℝ≥0∞) (v : S × Y) :=
  a*π v.2/payload D v.1 v.2

variable (D : S → Measure (Y × S)) [∀ s,IsProbabilityMeasure (D s)] (π : PMF Y) (a : ℝ≥0∞)

omit [Fintype S] [Fintype Y] [MeasurableSingletonClass S] [MeasurableSingletonClass Y] in
theorem chance_le (minor : ∀ s y,a*π y ≤ payload D s y) (v : S × Y) : chance D π a v ≤ 1 := by
  have fin : payload D v.1 v.2 ≠ ∞ := measure_ne_top _ _
  rw [chance,ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inl fin),one_mul]
  exact minor _ _

omit [Fintype S] [Fintype Y] [MeasurableSingletonClass S] [MeasurableSingletonClass Y] in
theorem acceptance_mass (minor : ∀ s y,a*π y ≤ payload D s y) (s : S) (y : Y) :
    payload D s y*chance D π a (s,y) = a*π y := by
  by_cases hz : payload D s y = 0
  · have z : a*π y=0 := le_antisymm ((minor s y).trans_eq hz) bot_le
    rw [hz,zero_mul,z]
  · exact ENNReal.mul_div_cancel hz (measure_ne_top _ _)

def tagLaw (ha : a ≤ 1) : PMF (Option Y) :=
  PMF.ofFintype (fun z => z.elim (1-a) (fun y => a*π y)) (by
    have mass : (∑ y,π y) = 1 := by simpa only [tsum_fintype] using π.tsum_coe
    rw [Fintype.sum_option]
    change (1-a)+(∑ y,a*π y) = 1
    rw [← mul_sum,mass,mul_one,tsub_add_cancel_of_le ha])

def mark (s : S) (z : (Y × S) × Table S Y) : Option Y × S :=
  (if z.2 (s,z.1.1) then some z.1.1 else none,z.1.2)

omit [Fintype S] [Fintype Y] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem terminal_unchanged (s : S) (z : (Y × S) × Table S Y) : (mark s z).2 = z.1.2 := rfl

variable [MeasurableSpace (Option Y)] [MeasurableSingletonClass (Option Y)]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private lemma option_probability {μ ν : Measure (Option Y)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (some_eq : ∀ y : Y,μ {some y} = ν {some y}) : μ = ν := by
  apply Measure.ext_of_singleton
  intro z
  cases z with
  | some y => exact some_eq y
  | none =>
    have eqn (η : Measure (Option Y)) [IsProbabilityMeasure η] :
        η {none} + (∑ y : Y,η {some y}) = 1 := by
      have h := η.toPMF.tsum_coe
      simpa only [tsum_fintype,Fintype.sum_option,Measure.toPMF_apply] using h
    have hh := (eqn μ).trans (eqn ν).symm
    simp_rw [some_eq] at hh
    exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ν _)).mp hh

theorem tagged_row (ha : a ≤ 1) (minor : ∀ s y,a*π y ≤ payload D s y) (s : S) :
    let U := tables (chance D π a) (chance_le D π a minor)
    ((((D s).prod U.toMeasure).map (mark s)).map Prod.fst) = (tagLaw π a ha).toMeasure := by
  classical
  let U := tables (chance D π a) (chance_le D π a minor)
  let f := fun z : (Y × S) × Table S Y => (mark s z).1
  have mf : Measurable f := measurable_of_finite f
  change ((((D s).prod U.toMeasure).map (mark s)).map Prod.fst) = _
  rw [Measure.map_map measurable_fst (measurable_of_finite (mark s))]
  change (((D s).prod U.toMeasure).map f) = _
  let inst := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr (inferInstance : IsProbabilityMeasure ((D s).prod U.toMeasure))
  apply option_probability
  intro y
  have box : f ⁻¹' {some y} = (Prod.fst ⁻¹' {y}) ×ˢ {b | b (s,y) = true} := by
    ext z
    rcases z with ⟨⟨v,t⟩,b⟩
    by_cases hy : v=y
    · subst v
      cases hh : b (s,y) <;> simp [f,mark,hh]
    · cases hh : b (s,v) <;> simp [f,mark,hh,hy]
  rw [Measure.map_apply mf (measurableSet_singleton _),box,Measure.prod_prod,lookup,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact acceptance_mass D π a minor s y

end
end BanajiYu.Signed.Mark

#print axioms BanajiYu.Signed.Mark.lookup
#print axioms BanajiYu.Signed.Mark.chance_le
#print axioms BanajiYu.Signed.Mark.acceptance_mass
#print axioms BanajiYu.Signed.Mark.terminal_unchanged
#print axioms BanajiYu.Signed.Mark.tagged_row
