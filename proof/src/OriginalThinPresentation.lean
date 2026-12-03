import OriginalThinMarks

/-! Positive original correlation dimension supplies the nonzero swap and
its positive probability in each active coordinate. -/
namespace BanajiYu.Signed.Thin
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix RealClock Metric
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

theorem raw_positive {ι : Type*} [Fintype ι] (p : PMF ι) (pos : ∀ a,0 < p a) {n : ℕ} (R : Rule ι n) :
    0 < rawRuleLaw p n R := by
  cases R with
  | mk t w =>
    rw [Threshold.raw_rule_mass]
    have h {m : ℕ} (v : Word ι m) : iidWord p m v ≠ 0 := by
      rw [iidWord,wordLaw_apply]
      exact prod_ne_zero_iff.mpr fun i _ => (pos (v i)).ne'
    exact (mul_ne_zero (h t) (h w)).bot_lt

variable {k : ℕ} {μ : Fin k → Measure ℝ} (A : ∀ i,Presentation (μ i))

theorem actual_thin_coordinates (positive : ∀ i,0 < lowerCorrelationDimension (μ i)) :
    ∀ᶠ n : ℕ in atTop,
      let C := coordinates A n
      let p := weights A n
      (∀ i,Nonempty (SwapGeometry (C i).sys n)) ∧
      ∀ᵐ w ∂stationaryPaths C p,∀ i,∃ (s : ℝ) (K : ℝ≥0),0 < s ∧ ∀ y r,0 < r →
        binaryLaw (amplitudes (C i).sys (w i).rule) (ball y r) ≤ ENNReal.ofReal ((K:ℝ)*r^s) := by
  have geo (i : Fin k) : ∀ᶠ n : ℕ in atTop,Nonempty (SwapGeometry (systemOf (A i).sys) n) := by
    let _ : Nonempty (Fin (A i).sys.count) := ⟨Classical.choose (A i).symbols.support_nonempty⟩
    exact original_swap_geometry _
  filter_upwards [eventually_all.mpr geo,eventually_all.mpr (fun i => original_coordinate_branch A i (d := 0) le_rfl (positive i))] with n g branch
  let C := coordinates A n
  let p := weights A n
  refine ⟨g,ae_all_iff.mpr ?_⟩
  intro i
  have pos : 0 < meanReward C p i := by
    have h := (lt_div_iff₀ (meanRoof_pos C p i)).mp (branch i)
    simpa only [zero_mul] using h
  obtain ⟨a,b,ne⟩ := original_noncommuting C p i pos
  let v : Rule (Fin (C i).size) n := ⟨![a,b],fun _ => a⟩
  have move : flipShift (C i).sys v.thin ≠ 0 := neg_ne_zero.mpr ne
  have weightsPos (a : Fin (C i).size) : 0 < p i a := by
    change 0 < ((A i).w a:ℝ≥0∞)
    exact ENNReal.coe_pos.mpr ((A i).positive a)
  obtain ⟨s,hs,typ⟩ := original_thin_power (C i).sys (Classical.choice (g i)) (rawRuleLaw (p i) n) v (raw_positive (p i) weightsPos v) move
  have law := (measurePreserving_eval (fun i => stationaryCoordinate (C i).sys (rawRuleLaw (p i) n)) i).quasiMeasurePreserving.ae typ
  filter_upwards [law] with w hw
  obtain ⟨K,hK⟩ := hw
  exact ⟨s,K,hs,hK⟩

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.actual_thin_coordinates

