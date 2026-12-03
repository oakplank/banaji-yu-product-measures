import CoupledPrefix
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A deterministic subset of strides on a fixed conditional rule path.
Complete the erased slots alike in both prefixes. The retained infinite law
convolves with the erased law to give exactly the original scalar law. -/
namespace BanajiYu.Signed.Mask
open Finset Set Filter MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal Topology BigOperators
noncomputable section

variable {A : ℕ → Type*}
abbrev Word (I : Set ℕ) (m : ℕ) := (j : {j : Fin m // j.val ∈ I}) → A j.val.val

def fill (I : Set ℕ) [DecidablePred (· ∈ I)] (ref : ∀ j,A j) {m : ℕ}
    (w : Word (A := A) I m) (j : Fin m) : A j :=
  if h : j.val ∈ I then w ⟨j,h⟩ else ref j

def value (b : ℝ) (digit : (j : ℕ) → A j → ℝ) (I : Set ℕ) [DecidablePred (· ∈ I)]
    {m : ℕ} (w : Word (A := A) I m) : ℝ :=
  ∑ j : Fin m, if h : j.val ∈ I then b^j.val * digit j.val (w ⟨j,h⟩) else 0

theorem masked_gap (T D : ℝ) (digit : (j : ℕ) → A j → ℝ)
    (gap : ExponentialGap T D digit) (I : Set ℕ) [DecidablePred (· ∈ I)] (ref : ∀ j,A j) :
    ∀ᶠ m : ℕ in atTop, ∀ u v : Word (A := A) I m, u ≠ v →
      Real.exp (-D*m) ≤ |value (Real.exp (-T)) digit I u-value (Real.exp (-T)) digit I v| := by
  filter_upwards [gap] with m hm
  intro u v hne
  have inj : Function.Injective (fill I ref (m := m)) := by
    intro u v he
    funext j
    simpa [fill,j.property] using congrFun he j.val
  let b := Real.exp (-T)
  let c := ∑ j : Fin m, if j.val ∈ I then 0 else b^j.val * digit j (ref j)
  have decomp (w : Word (A := A) I m) :
      prefixValue b digit m (fill I ref w) = value b digit I w + c := by
    unfold prefixValue value c
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases h : j.val ∈ I <;> simp [fill,h]
  have h := hm (fill I ref u) (fill I ref v) (inj.ne hne)
  change _ ≤ |prefixValue b digit m _ - prefixValue b digit m _| at h
  simpa only [decomp,add_sub_add_right_eq_sub] using h

/-- All Borel sets of Hausdorff dimension below d receive zero mass. -/
def LowerBound (ν : Measure ℝ) (d : ℝ≥0∞) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → dimH B < d → ν B = 0

def sumLaw (ν η : Measure ℝ) := (ν.prod η).map (fun p : ℝ × ℝ => p.1 + p.2)

theorem lowerBound_sum (ν η : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (d : ℝ≥0∞) (h : LowerBound ν d) : LowerBound (sumLaw ν η) d := by
  intro B hB hd
  have hf : Measurable (fun p : ℝ × ℝ => p.1+p.2) := by fun_prop
  rw [sumLaw,Measure.map_apply hf hB,Measure.prod_apply_symm (hf hB)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Eventually.of_forall
  intro y
  let e := IsometryEquiv.addRight y
  exact h (e ⁻¹' B) (e.continuous.measurable hB) ((e.dimH_preimage B).trans_lt hd)

variable [∀ j,Fintype (A j)] [∀ j,MeasurableSpace (A j)] [∀ j,MeasurableSingletonClass (A j)]

def part (b : ℝ) (digit : (j : ℕ) → A j → ℝ) (I : Set ℕ) (w : ∀ j,A j) :=
  ∑' j : ℕ, I.indicator (fun j => b^j * digit j (w j)) j

/-- Applied on the conditional independent digit measure. The stride mask need
only be fixed when that conditional law is evaluated. -/
theorem sum_disintegration {b M : ℝ} (hb : 0 ≤ b) (hlt : b < 1)
    (digit : (j : ℕ) → A j → ℝ) (hM : ∀ j w, |digit j w| ≤ M)
    (p : (j : ℕ) → PMF (A j)) (I : Set ℕ) :
    fullScalarLaw b digit p =
      sumLaw ((digitMeasure p).map (part b digit I)) ((digitMeasure p).map (part b digit Iᶜ)) := by
  classical
  let P := digitMeasure p
  let V (j : ℕ) := MeasurableSpace.comap (fun w : (j : ℕ) → A j => w j) inferInstance
  let W (J : Set ℕ) := ⨆ j ∈ J,V j
  have vm (j : ℕ) : V j ≤ (inferInstance : MeasurableSpace ((i : ℕ) → A i)) :=
    (measurable_pi_apply j).comap_le
  have wm (J : Set ℕ) : W J ≤ (inferInstance : MeasurableSpace ((i : ℕ) → A i)) :=
    iSup_le fun j => iSup_le fun _ => vm j
  have meas (J : Set ℕ) : Measurable[W J] (part b digit J) := by
    let inst : MeasurableSpace ((j : ℕ) → A j) := W J
    unfold part
    apply Measurable.tsum
    intro j
    by_cases hj : j ∈ J
    · simp only [Set.indicator_of_mem hj]
      have ev : Measurable[W J] (fun w : (j : ℕ) → A j => w j) :=
        Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
      exact measurable_const.mul ((measurable_of_countable (digit j)).comp ev)
    · simp only [Set.indicator_of_notMem hj]
      exact measurable_const
  have raw (J : Set ℕ) : Measurable (part b digit J) := (meas J).mono (wm J) le_rfl
  have ind : iIndep V P := iIndepFun_infinitePi (P := fun j => (p j).toMeasure)
    (X := fun _ x => x) (fun _ => measurable_id)
  have split : IndepFun (part b digit I) (part b digit Iᶜ) P :=
    indep_of_indep_of_le (indep_iSup_of_disjoint vm ind disjoint_compl_right)
      (meas I).comap_le (meas Iᶜ).comap_le
  have total (w : ∀ j,A j) : part b digit I w + part b digit Iᶜ w =
      ∑' j, b^j * digit j (w j) := by
    let u := fun j => b^j * digit j (w j)
    have bound (j) : ‖u j‖ ≤ b^j*M := by
      simp only [u,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hb _)]
      exact mul_le_mul_of_nonneg_left (hM j _) (pow_nonneg hb _)
    have su := (Summable.of_nonneg_of_le (fun j => norm_nonneg (u j)) bound
      ((summable_geometric_of_lt_one hb hlt).mul_right M)).of_norm
    rw [part,part,← (su.indicator I).tsum_add (su.indicator Iᶜ)]
    exact tsum_congr fun j => by by_cases hj : j ∈ I <;> simp [hj,u]
  let f := fun w => (part b digit I w,part b digit Iᶜ w)
  have mf : Measurable f := (raw I).prodMk (raw Iᶜ)
  have addm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  rw [sumLaw,← split.map_prod_eq_prod_map_map (raw I).aemeasurable (raw Iᶜ).aemeasurable,
    Measure.map_map addm mf]
  exact congrArg P.map (funext fun w => (total w).symm)

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.masked_gap
#print axioms BanajiYu.Signed.Mask.lowerBound_sum
#print axioms BanajiYu.Signed.Mask.sum_disintegration
