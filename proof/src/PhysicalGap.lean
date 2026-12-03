import ClockProjection
import PhysicalMarginal

/-! Construct the signed system and lattice data from the original similarities.
The coefficient probability below is the map of the original product input. -/

namespace BanajiYu.Signed
open Finset Set MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

def systemOf (S : Similarities) : System (Fin S.count) where
  map i := ⟨S.slope i,S.offset i⟩
  lo := -radius S
  hi := radius S
  hull := neg_le_self (radius_pos S).le
  nonzero i := abs_pos.mp (S.contracting i).1
  contract i := (S.contracting i).2
  stable i x hx := by
    have hx' := abs_le.mpr hx
    have h := map_into S i 0 (show |x| ≤ radius S + (0:ℕ) + 1 by simpa using hx'.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)))
    simpa [Aff.eval,Similarities.act,add_comm] using abs_le.mp h

private theorem list_magnitude (S : Similarities) (l : List (Fin S.count)) (g : ℝ)
    (ticks : Fin S.count → ℕ) (h : ∀ i, |S.slope i| = Real.exp (-(ticks i : ℝ)*g)) :
    |(composition (systemOf S) l).scale| = Real.exp (-((l.map ticks).sum : ℝ)*g) := by
  induction l with
  | nil => simp [composition]
  | cons i l ih =>
    change |S.slope i * (composition (systemOf S) l).scale| = _
    rw [abs_mul,h,ih,← Real.exp_add]
    congr 1
    simp
    ring

def blockTicks {ι : Type*} (ticks : ι → ℕ) {n : ℕ} (R : Rule ι n) :=
  ((List.ofFn R.thin).map ticks).sum + ((List.ofFn R.thick).map ticks).sum

/-- Unequal integer durations of the original generators give a legal clock.
Choosing a larger fixed residue modulus is allowed for the same input law. -/
def coordinateOf (S : Similarities) (n : ℕ) (g : ℝ) (ticks : Fin S.count → ℕ)
    (pos : ∀ i, 0 < ticks i) (h : ∀ i, |S.slope i| = Real.exp (-(ticks i : ℝ)*g)) :
    Coordinate n g where
  size := S.count
  sys := systemOf S
  q := ⌈2*radius S+4⌉₊
  margin := by
    change radius S - -radius S + 2 ≤ _
    linarith [Nat.le_ceil (2*radius S+4)]
  lattice := {
    ticks := blockTicks ticks
    pos := by
      intro R
      unfold blockTicks
      rw [List.ofFn_succ (f := R.thin)]
      simp only [List.map_cons,List.sum_cons]
      have := pos (R.thin 0)
      omega
    magnitude := by
      intro R
      change |(composition (systemOf S) (List.ofFn R.thin)).scale *
        (composition (systemOf S) (List.ofFn R.thick)).scale| = _
      rw [abs_mul,list_magnitude S _ g ticks h,list_magnitude S _ g ticks h,← Real.exp_add]
      congr 1
      simp only [blockTicks,Nat.cast_add]
      ring }

variable {k n : ℕ} {g : ℝ}

/-- All original input probabilities enter through the authors' Fourier definition.
Only the active coordinates of this lattice group need positive exponent. -/
theorem ae_physical_gap (V : Fin (k+1) → Coordinate n g) (hg : 0 < g) (p : ℕ) (hp : 0 < p)
    (μ : Fin (k+1) → Measure ℝ) (hm : ∀ i, SelfSimilarLaw (μ i))
    (hpos : ∀ i, (μ i).support ⊆ Ioi 0) (hκ : ∀ i, 0 < lowerCorrelationDimension (μ i)) :
    ∃ D > (0:ℝ), ∀ᵐ x ∂Measure.pi μ, ∀ P : Paths V,
      Prefix.ExponentialGap ((p:ℝ)*g) D (digit V P p (fun i => (x i)⁻¹)) := by
  classical
  let a := univ.inf' (Finset.univ_nonempty : (univ : Finset (Fin (k+1))).Nonempty)
    (fun i => lowerCorrelationDimension (μ i))
  have ha : 0 < a := (lt_inf'_iff _).mpr (fun i _ => hκ i)
  let s := a/4
  have hs : 0 < s := by dsimp [s]; positivity
  have less (i) : 2*s < lowerCorrelationDimension (μ i) := by
    have hi : a ≤ lowerCorrelationDimension (μ i) := inf'_le _ (mem_univ i)
    dsimp [s]
    linarith
  choose K bound using fun i => reciprocal_power (μ i) (hm i) (hpos i) hs (less i)
  let ν := fun i => (μ i).map (fun x : ℝ => x⁻¹)
  let inst (i) : IsProbabilityMeasure (μ i) := (hm i).1
  let inst' (i) : IsProbabilityMeasure (ν i) := (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have allBound (i y r) (hr : 0 < r) :
      ν i (Metric.ball y r) ≤ ENNReal.ofReal (((∑ j,K j : ℝ≥0):ℝ)*r^s) := by
    apply (bound i y r hr).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
    exact_mod_cast single_le_sum (f := K) (fun _ _ => bot_le) (mem_univ i)
  obtain ⟨D,hD,he⟩ := ae_all_paths_gap V hg p hp ν s hs (∑ j,K j) allBound
  have measureMap := measurePreserving_pi μ ν (f := fun _ (x:ℝ) => x⁻¹)
    (fun i => (⟨measurable_inv,rfl⟩ : MeasurePreserving _ (μ i) (ν i)))
  exact ⟨D,hD,measureMap.quasiMeasurePreserving.ae he⟩

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.coordinateOf
#print axioms BanajiYu.Signed.ae_physical_gap
