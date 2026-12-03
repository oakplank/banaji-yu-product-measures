import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Exponential separation at a fixed physical gradient in a family of phases.
The gradient coordinates have independent laws. The phase family itself may
have arbitrary dependencies; only measurability of each difference is used. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace BanajiYu

/-- Conditioning on all coordinates other than j bounds the probability of a
small projected difference by the mass of one interval for the jth law. -/
theorem projected_interval_le_of_coordinate {k : ℕ} (μ : Fin (k+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (a : Fin (k+1) → ℝ) (j : Fin (k+1))
    (hj : a j ≠ 0) {r : ℝ} {M : ℝ≥0∞}
    (small : ∀ y : ℝ, μ j (Metric.ball y (r / |a j|)) ≤ M) (t : ℝ) :
    Measure.pi μ {v | |(∑ i, a i * v i) - t| < r} ≤ M := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) j
  let ν := Measure.pi fun i : Fin k => μ (j.succAbove i)
  let rest (y : Fin k → ℝ) := ∑ i, a (j.succAbove i) * y i
  let s : Set (ℝ × (Fin k → ℝ)) := {p | |a j*p.1 + rest p.2 - t| < r}
  have hs : MeasurableSet s := by
    dsimp [s, rest]
    apply measurableSet_lt <;> fun_prop
  have hpre : {v | |(∑ i, a i * v i) - t| < r} = e ⁻¹' s := by
    ext v
    change |(∑ i, a i * v i) - t| < r ↔
      |a j*v j + (∑ i : Fin k, a (j.succAbove i)*v (j.succAbove i)) - t| < r
    rw [Fin.sum_univ_succAbove _ j]
  have he : MeasurePreserving e (Measure.pi μ) ((μ j).prod ν) :=
    measurePreserving_piFinSuccAbove μ j
  rw [hpre, he.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm hs]
  have bound (y : Fin k → ℝ) : μ j ((fun x : ℝ => (x,y)) ⁻¹' s) ≤ M := by
    apply le_trans (measure_mono ?_) (small ((t-rest y)/a j))
    intro x hx
    change |a j*x+rest y-t| < r at hx
    rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (abs_pos.mpr hj), ← abs_mul]
    rwa [show (x-(t-rest y)/a j)*a j = a j*x+rest y-t by field_simp; ring]
  calc
    _ ≤ ∫⁻ _ : Fin k → ℝ, M ∂ν := lintegral_mono bound
    _ = M := by simp [ν]

/-- A bound on the mass of marginal intervals, an upper bound on the number
of word pairs, and summability imply eventual separation at almost every
phase for almost every fixed gradient. Pairs may be padded with zeros. -/
theorem ae_projected_separation {T : Type*} [MeasurableSpace T] (phase : Measure T)
    [IsProbabilityMeasure phase] {k : ℕ} (μ : Fin (k+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (count : ℕ → ℕ)
    (coef : (n : ℕ) → Fin (count n) → T → Fin (k+1) → ℝ)
    (hcoef : ∀ n l i, Measurable fun θ => coef n l θ i)
    (gap radius : ℕ → ℝ) (hgap : ∀ n, 0 < gap n) (hrad : ∀ n, 0 ≤ radius n)
    (mass : ℕ → ℝ≥0∞)
    (marginal : ∀ n i y, μ i (Metric.ball y (radius n / gap n)) ≤ mass n)
    (hsum : (∑' n, (count n : ℝ≥0∞) * mass n) ≠ ∞) :
    ∀ᵐ v ∂Measure.pi μ, ∀ᵐ θ ∂phase, ∀ᶠ n in atTop, ∀ l : Fin (count n),
      (∃ i, gap n ≤ |coef n l θ i|) → radius n ≤ |∑ i, coef n l θ i * v i| := by
  let pair (n : ℕ) (l : Fin (count n)) : Set ((Fin (k+1) → ℝ) × T) :=
    {z | (∃ i, gap n ≤ |coef n l z.2 i|) ∧ |∑ i, coef n l z.2 i * z.1 i| < radius n}
  let bad (n : ℕ) := ⋃ l, pair n l
  have hp (n : ℕ) (l : Fin (count n)) : MeasurableSet (pair n l) := by
    have hm (i : Fin (k+1)) :
        Measurable (fun z : (Fin (k+1) → ℝ) × T => coef n l z.2 i) :=
      (hcoef n l i).comp measurable_snd
    change MeasurableSet
      ({z : (Fin (k+1) → ℝ) × T | ∃ i, gap n ≤ |coef n l z.2 i|} ∩
        {z | |∑ i, coef n l z.2 i * z.1 i| < radius n})
    apply MeasurableSet.inter
    · rw [show {z : (Fin (k+1) → ℝ) × T | ∃ i, gap n ≤ |coef n l z.2 i|} =
          ⋃ i, {z | gap n ≤ |coef n l z.2 i|} by ext; simp]
      exact MeasurableSet.iUnion fun i =>
        measurableSet_le measurable_const (continuous_abs.measurable.comp (hm i))
    · apply measurableSet_lt <;> fun_prop
  have hpair (n : ℕ) (l : Fin (count n)) :
      ((Measure.pi μ).prod phase) (pair n l) ≤ mass n := by
    rw [Measure.prod_apply_symm (hp n l)]
    calc
      _ ≤ ∫⁻ _ : T, mass n ∂phase := by
        apply lintegral_mono
        intro θ
        by_cases h : ∃ i, gap n ≤ |coef n l θ i|
        · obtain ⟨i,hi⟩ := h
          have hn := (hgap n).trans_le hi
          have one := projected_interval_le_of_coordinate μ (coef n l θ) i
            (abs_pos.mp hn) (r := radius n) (M := mass n)
            (fun y => (measure_mono (Metric.ball_subset_ball
              (div_le_div_of_nonneg_left (hrad n) (hgap n) hi))).trans (marginal n i y)) 0
          simp only [sub_zero] at one
          exact (measure_mono (fun v hv => hv.2)).trans one
        · have hempty : (fun v => (v, θ)) ⁻¹' pair n l = ∅ := by
            ext v
            simp [pair, h]
          simp [hempty]
      _ = _ := by simp
  have hbad (n : ℕ) : ((Measure.pi μ).prod phase) (bad n) ≤ count n * mass n := by
    calc
      _ ≤ ∑ l, ((Measure.pi μ).prod phase) (pair n l) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin (count n), mass n := Finset.sum_le_sum (fun l _ => hpair n l)
      _ = _ := by simp
  have hfinite : (∑' n, ((Measure.pi μ).prod phase) (bad n)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hbad)
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_eventually_notMem hfinite)] with v hv
  filter_upwards [hv] with θ hθ
  filter_upwards [hθ] with n hn
  intro l h
  exact le_of_not_gt fun y => hn (mem_iUnion.mpr ⟨l,h,y⟩)

/-- If prefix counts grow like A^n and a coordinate gap is at least g^n,
an interval mass bound with exponent ζ gives a projected gap of r^n whenever
A * (r/g)^ζ < 1. No independence condition is imposed on the phases. -/
theorem ae_exponential_projected_separation {T : Type*} [MeasurableSpace T]
    (phase : Measure T) [IsProbabilityMeasure phase] {k : ℕ}
    (μ : Fin (k+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (count : ℕ → ℕ) (A : ℕ) (hcount : ∀ n, count n ≤ A^n)
    (coef : (n : ℕ) → Fin (count n) → T → Fin (k+1) → ℝ)
    (hcoef : ∀ n l i, Measurable fun θ => coef n l θ i)
    (g r ζ : ℝ) (hg : 0 < g) (hr : 0 < r) (C : ℝ≥0)
    (hsmall : (A : ℝ) * (r/g)^ζ < 1)
    (marginal : ∀ i y s, 0 < s →
      μ i (Metric.ball y s) ≤ ENNReal.ofReal ((C : ℝ) * s^ζ)) :
    ∀ᵐ v ∂Measure.pi μ, ∀ᵐ θ ∂phase, ∀ᶠ n in atTop, ∀ l : Fin (count n),
      (∃ i, g^n ≤ |coef n l θ i|) → r^n ≤ |∑ i, coef n l θ i * v i| := by
  let u : ℝ≥0 := ⟨(r/g)^ζ, Real.rpow_nonneg (div_pos hr hg).le _⟩
  let B : ℝ≥0 := A * u
  have hB : B < 1 := by
    change ((A : ℝ≥0) : ℝ) * (r/g)^ζ < 1
    simpa only [NNReal.coe_natCast] using hsmall
  apply ae_projected_separation phase μ count coef hcoef (fun n => g^n) (fun n => r^n)
    (fun n => pow_pos hg n) (fun n => (pow_pos hr n).le) (fun n => (C*u^n : ℝ≥0))
  · intro n i y
    apply (marginal i y _ (div_pos (pow_pos hr n) (pow_pos hg n))).trans
    rw [← div_pow, ← Real.rpow_pow_comm (div_pos hr hg).le]
    change ENNReal.ofReal ((C : ℝ) * (u : ℝ)^n) ≤ ((C*u^n : ℝ≥0) : ℝ≥0∞)
    rw [← NNReal.coe_pow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
  · have hs : (∑' n : ℕ, ((C*B^n : ℝ≥0) : ℝ≥0∞)) ≠ ∞ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mpr ((NNReal.summable_geometric hB).mul_left C)
    apply ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum (fun n => ?_))
    have hc : (count n : ℝ≥0∞) ≤ (A : ℝ≥0∞)^n := by exact_mod_cast hcount n
    calc
      _ ≤ (A : ℝ≥0∞)^n * ((C*u^n : ℝ≥0) : ℝ≥0∞) := mul_le_mul_left hc _
      _ = ((C*B^n : ℝ≥0) : ℝ≥0∞) := by
        simp only [B, mul_pow, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast]
        ac_rfl

/-- When the two coordinates are equal, their difference vanishes on an
entire probability space, at every positive radius. -/
theorem diagonal_difference_mass_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    μ.map (fun x : ℝ => (x,x)) {z : ℝ × ℝ | |z.1-z.2| < r} = 1 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)]
  simp [Set.preimage, hr]

#print axioms projected_interval_le_of_coordinate
#print axioms ae_projected_separation
#print axioms ae_exponential_projected_separation
#print axioms diagonal_difference_mass_one

end BanajiYu
