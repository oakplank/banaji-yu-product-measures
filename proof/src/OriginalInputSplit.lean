import OriginalInputLaw
import OriginalThinMarks

/-! Fix the entire raw path. The original physical input is the sum of
the redraw with all thin words kept in order and an independent binary law. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix Thin Metric
open scoped ENNReal BigOperators Topology NNReal
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) (q n : ℕ)

omit [Fintype ι] in
theorem orient_scale (t : Word ι 2) (b : Bool) : (wordMap S (oriented t b)).scale=(wordMap S t).scale := by
  cases b with
  | false => rfl
  | true => exact exchanged_scale S t

theorem drawn_scale (R : Rule ι n) (b : Bool) (Z : Table S q n) :
    ((pairedSystem S n).map (draw S q n (R,b,Z))).scale=slope S R := by
  change (wordMap S (oriented R.thin b)).scale*(wordMap S (Z R).val).scale=_
  rw [orient_scale]
  exact full_scale S (Z R)

theorem drawn_shift (R : Rule ι n) (b : Bool) (Z : Table S q n) :
    ((pairedSystem S n).map (draw S q n (R,b,Z))).shift-
      ((pairedSystem S n).map (draw S q n (R,false,Z))).shift=bit (flipShift S R.thin) b := by
  cases b with
  | false => simp [bit]
  | true =>
    let x := (wordMap S (Z R).val).shift
    change (wordMap S (flipWord R.thin)).eval x-(wordMap S R.thin).eval x= -shiftDifference S (R.thin 0) (R.thin 1)
    linarith [exchanged_shift S R.thin x]

theorem input_split (G : SwapGeometry S n) (r : ℕ → Rule ι n) (u : ℕ → Bool) (Z : ℕ → Table S q n) :
    input S q n r (u,Z)=input S q n r (fun _ => false,Z)+binary (amplitudes S r) u := by
  let R := pairedSystem S n
  let w := fun (v : ℕ → Bool) => realizedWords S q n (r,v,Z)
  let a := fun j => slope S (r j)
  have eqS (v : ℕ → Bool) : (fun i => (R.map (w v i)).scale)=a := funext fun i => drawn_scale S q n (r i) (v i) (Z i)
  have su (v : ℕ → Bool) := summable_value R (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (paired_quarter S n G) (w v)
  let o := fun _ : ℕ => false
  have sub : input S q n r (u,Z)-input S q n r (o,Z)=binary (amplitudes S r) u := by
    change (∑' j,discount (fun i => (R.map (w u i)).scale) j*(R.map (w u j)).shift)-
      (∑' j,discount (fun i => (R.map (w o i)).scale) j*(R.map (w o j)).shift)=_
    rw [← (su u).tsum_sub (su o),eqS u,eqS o]
    apply tsum_congr
    intro j
    rw [← mul_sub,show (R.map (w u j)).shift-(R.map (w o j)).shift=bit (flipShift S (r j).thin) (u j)
      from drawn_shift S q n (r j) (u j) (Z j)]
    change discount a j*bit (flipShift S (r j).thin) (u j)=bit (discount a j*flipShift S (r j).thin) (u j)
    cases u j <;> simp [bit]
  change input S q n r (u,Z)=input S q n r (o,Z)+binary (amplitudes S r) u
  linarith

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem conditional_interval (G : SwapGeometry S n) (r : ℕ → Rule ι n) {s : ℝ} (K : ℝ≥0)
    (mass : ∀ y a,0 < a → binaryLaw (amplitudes S r) (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s)) :
    ∀ y a,0 < a → conditional S q n r (ball y a) ≤ ENNReal.ofReal ((K:ℝ)*a^s) := by
  intro y a ha
  let seed := Components.seeds (fun R : Rule ι n => choiceLaw S q R)
  let E := input S q n r ⁻¹' ball y a
  have mE : MeasurableSet E := (measurable_input_at S q n r) measurableSet_ball
  have sectionBound (Z : ℕ → Table S q n) : coins ((fun u => (u,Z)) ⁻¹' E) ≤ ENNReal.ofReal ((K:ℝ)*a^s) := by
    let x := input S q n r (fun _ => false,Z)
    have same : (fun u => (u,Z)) ⁻¹' E=binary (amplitudes S r) ⁻¹' ball (y-x) a := by
      ext u
      change |input S q n r (u,Z)-y| < a ↔ |binary (amplitudes S r) u-(y-x)| < a
      rw [input_split S q n G]
      rw [show input S q n r (fun _ => false,Z)+binary (amplitudes S r) u-y = binary (amplitudes S r) u-(y-x) by dsimp [x]; ring]
    rw [same,← Measure.map_apply (measurable_binary _) measurableSet_ball]
    exact mass (y-x) a ha
  rw [conditional,Measure.map_apply (measurable_input_at S q n r) measurableSet_ball]
  change (coins.prod seed) E ≤ _
  rw [Measure.prod_apply_symm mE]
  exact (lintegral_mono sectionBound).trans_eq (by simp)

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.input_split
#print axioms BanajiYu.Signed.Coding.conditional_interval
