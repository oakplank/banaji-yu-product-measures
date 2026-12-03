import AffineEntropy
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.ConditionalProbability

/-! Leave the actual random tail unscaled in the entropy inverse theorem.
Only the finite prefix and the final sum change coordinates. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass Filter
open scoped ENNReal BigOperators MeasureTheory
noncomputable section

def physicalSum (π θ : Measure ℝ) (s : ℝ) := (π.prod θ).map fun z => z.1+s*z.2
def inTailUnits (π : Measure ℝ) (s c : ℝ) := π.map fun x => (x-c)/s
def toPhysical (ν : Measure ℝ) (s c : ℝ) := ν.map fun x => c+s*x

/-- The independent convolution in tail units pushes forward to the exact
physical sum for an arbitrary nonzero scale and an arbitrary center. -/
theorem convolution_to_physical (π θ : Measure ℝ) [SFinite π] [SFinite θ] {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    physicalSum π θ s = toPhysical ((inTailUnits π s c) ∗ θ) s c := by
  let f := fun x : ℝ => (x-c)/s
  let g := fun x : ℝ => c+s*x
  have mf : Measurable f := (measurable_id.sub measurable_const).div_const _
  have mg : Measurable g := measurable_const.add (measurable_const.mul measurable_id)
  have split : (π.map f).prod θ = (π.prod θ).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map π θ mf measurable_id
  unfold physicalSum toPhysical Measure.conv inTailUnits
  rw [split,Measure.map_map measurable_add (mf.prodMap measurable_id),Measure.map_map mg
    (measurable_add.comp (mf.prodMap measurable_id))]
  apply congrArg (π.prod θ).map
  funext z
  change z.1+s*z.2 = c+s*((z.1-c)/s+z.2)
  field_simp; ring

private lemma pieces (π : Measure ℝ) (R : ℝ) (hR : ∀ᵐ x ∂π, |x| ≤ R) (j : ℕ) :
    π = Measure.sum (fun i : cells R j => π.restrict (cellSet j i.val)) := by
  let C := fun i : cells R j => cellSet j i.val
  have cover : ∀ᵐ x ∂π, x ∈ ⋃ i, C i := hR.mono fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨_,in_cells R j hx⟩,rfl⟩
  have dis : Pairwise (fun i v => Disjoint (C i) (C v)) := by
    intro i v he
    exact Set.disjoint_left.mpr fun x hi hv => he (Subtype.ext (hi.symm.trans hv))
  calc
    _ = π.restrict (⋃ i, C i) := (Measure.restrict_eq_self_of_ae_mem cover).symm
    _ = _ := Measure.restrict_iUnion dis (fun i => measurableSet_eq_fun
      ((measurable_id.div_const _).floor) measurable_const)

private lemma restrict_conditional (π : Measure ℝ) [IsFiniteMeasure π] (j : ℕ) (z : ℤ) :
    π.restrict (cellSet j z) = π (cellSet j z) • conditional π j z := by
  by_cases hz : π (cellSet j z) = 0
  · rw [hz,zero_smul,Measure.restrict_eq_zero.mpr hz]
  · rw [conditional,smul_smul,ENNReal.mul_inv_cancel hz (measure_ne_top _ _),one_smul]

/-- Disclose the coarse prefix cell and use the true conditional prefix law.
Zero-mass cells have zero weight in the resulting mixture of convolutions. -/
theorem physical_mixture (π θ : Measure ℝ) [IsFiniteMeasure π] [SFinite θ] {s : ℝ} (hs : s ≠ 0)
    (R : ℝ) (hR : ∀ᵐ x ∂π, |x| ≤ R) (j : ℕ) :
    physicalSum π θ s = ∑ i : cells R j, π (cellSet j i.val) •
      toPhysical ((inTailUnits (conditional π j i.val) s (i.val*mesh j)) ∗ θ) s (i.val*mesh j) := by
  let I := cells R j
  let F := fun i : I => π.restrict (cellSet j i.val)
  have mf : Measurable fun z : ℝ × ℝ => z.1+s*z.2 := measurable_fst.add (measurable_const.mul measurable_snd)
  calc
    _ = physicalSum (Measure.sum F) θ s := congrArg (fun ν => physicalSum ν θ s) (pieces π R hR j)
    _ = Measure.sum (fun i : I => physicalSum (F i) θ s) := by
      rw [physicalSum,Measure.prod_sum_left,Measure.map_sum mf.aemeasurable]
      rfl
    _ = _ := by
      rw [Measure.sum_fintype]
      apply sum_congr rfl
      intro i _
      have inst : IsZeroOrProbabilityMeasure (conditional π j i.val) :=
        inferInstanceAs (IsZeroOrProbabilityMeasure (ProbabilityTheory.cond π (cellSet j i.val)))
      have eq : physicalSum (F i) θ s = π (cellSet j i.val) • physicalSum (conditional π j i.val) θ s := by
        rw [show F i = _ from restrict_conditional π j i.val,physicalSum,Measure.prod_smul_left,Measure.map_smul]
        all_goals first | rfl | exact mf.aemeasurable
      rw [eq,convolution_to_physical _ _ hs (i.val*mesh j)]

variable {D : ℕ → Type*} [∀ j,Fintype (D j)] [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)]

/-- This prefix is the distribution of the original word weights, and θ is
the infinite correctly shifted law. The equality concerns the full Borel law. -/
theorem actual_convolution_cut {b M : ℝ} (hb : 0 < b) (hlt : b < 1)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j)) (hd : ∀ j a, |d j a| ≤ M) (n : ℕ) :
    fullScalarLaw b d p = physicalSum (prefixLaw b d p n).toMeasure
      (fullScalarLaw b (fun j => d (j+n)) (fun j => p (j+n))) (b^n) := by
  let P := wordLaw (fun i : Fin n => p i)
  let T := digitMeasure (fun j => p (j+n))
  let f := prefixValue b d n
  let g := scalar b (fun j => d (j+n))
  have mf : Measurable f := measurable_of_finite _
  have mg : Measurable g := Measurable.tsum fun j => measurable_const.mul
    ((measurable_of_finite (d (j+n))).comp (measurable_pi_apply j))
  have ma : Measurable fun v : ℝ × ℝ => v.1+b^n*v.2 := measurable_fst.add (measurable_const.mul measurable_snd)
  rw [cut_law hb hlt d p hd n,physicalSum,prefixLaw,← PMF.toMeasure_map _ _ mf]
  change (P.toMeasure.prod T).map (fun w => f w.1+b^n*g w.2) =
    ((P.toMeasure.map f).prod (T.map g)).map (fun v => v.1+b^n*v.2)
  rw [Measure.map_prod_map _ _ mf mg,Measure.map_map ma (mf.prodMap mg)]
  rfl

theorem series_tail_unit_mixture {b M R : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hR : M/(1-b) ≤ R)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j)) (hd : ∀ j a, |d j a| ≤ M) (n j : ℕ) :
    let π := (prefixLaw b d p n).toMeasure
    let θ := fullScalarLaw b (fun l => d (l+n)) (fun l => p (l+n))
    fullScalarLaw b d p = ∑ i : cells R j, π (cellSet j i.val) •
      toPhysical ((inTailUnits (conditional π j i.val) (b^n) (i.val*mesh j)) ∗ θ)
        (b^n) (i.val*mesh j) := by
  let P := fun (w : (j : ℕ) → D j) => ∑ l ∈ range n, b^l*d l (w l)
  have mf : Measurable P := (range n).measurable_fun_sum fun l _ => measurable_const.mul
    ((measurable_of_finite (d l)).comp (measurable_pi_apply l))
  have hp : ∀ᵐ x ∂(prefixLaw b d p n).toMeasure, |x| ≤ R := by
    rw [← prefix_measure,ae_map_iff mf.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
    exact Eventually.of_forall fun w => (DyadicEntropy.scalar_tail_bounds hb.le hlt hM
      (fun l => d l (w l)) (fun l => hd ..) n).2.1.trans hR
  let θ := fullScalarLaw b (fun l => d (l+n)) (fun l => p (l+n))
  have mt : Measurable (scalar b (fun l => d (l+n))) := Measurable.tsum fun l => measurable_const.mul
    ((measurable_of_finite (d (l+n))).comp (measurable_pi_apply l))
  let inst : IsProbabilityMeasure θ := (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).mpr inferInstance
  apply (actual_convolution_cut hb hlt d p hd n).trans
  exact physical_mixture _ θ (pow_pos hb n).ne' R hp j

end
end BanajiYu.Components

#print axioms BanajiYu.Components.convolution_to_physical
#print axioms BanajiYu.Components.physical_mixture
#print axioms BanajiYu.Components.actual_convolution_cut
#print axioms BanajiYu.Components.series_tail_unit_mixture
