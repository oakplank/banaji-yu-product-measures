import OriginalTangent
import OriginalLogEndpoint
import BoxPrefixFaces
import LocalMixtureStep
import AffineBoxGain

/-! Localize and reassemble the genuine private-prefix product experiment. -/
namespace BanajiYu.Signed.RealClock
open Set Finset Filter MeasureTheory ProbabilityTheory Coding Thin Bands Chart Continue45
open scoped ENNReal BigOperators Convolution
noncomputable section
variable {k n : ℕ} (C : Fin (k+1) → Coordinate n) (τ : ℝ) (hτ : 0<τ) (P : Paths C) (N j : ℕ)

abbrev cutState := windowStart C τ hτ N P j 0
abbrev cutPrefix := PrefixLaw C (rawCuts C τ P N j)
abbrev cutTail := inputProducts C (pathStreams C (cutState C τ hτ P N j))
abbrev cutHeight := Real.exp (-(macroTime τ N j))
abbrev cutCoeff (v : addresses C τ P N j) := levelCoeff C (cutState C τ hτ P N j) (slopeAt C τ P N j v)
abbrev cutLift := fun z : addresses C τ P N j × (Fin (k+1) → ℝ) => place C τ P N j z.1 z.2
abbrev keptPrefix (a b : Fin (k+1) → ℝ) := (center C τ P N j) ⁻¹' rectangle a b

theorem cut_sample (geo : ∀ i,SwapGeometry (C i).sys n) :
    MeasurePreserving (cutLift C τ P N j) ((cutPrefix C τ P N j).prod (cutTail C τ hτ P N j)) (inputProducts C (pathStreams C P)) := by
  have h := product_prefix_sample C geo (pathStreams C P) (rawCuts C τ P N j)
  rwa [macro_shifted C τ hτ P N j] at h

theorem cut_close (geo : ∀ i,SwapGeometry (C i).sys n) :
    ∀ᵐ z ∂(cutPrefix C τ P N j).prod (cutTail C τ hτ P N j),∀ i,
      |cutLift C τ P N j z i-center C τ P N j z.1 i|≤cutHeight τ N j*coordBudget C^2 := by
  have h := all_tail_hulls C (cutState C τ hτ P N j) geo
  exact (Measure.quasiMeasurePreserving_snd (μ := cutPrefix C τ P N j) |>.ae h).mono
    (fun z hz i => place_close C τ hτ P N j z.1 z.2 hz i)

theorem true_local_step (geo : ∀ i,SwapGeometry (C i).sys n) (a b : Fin (k+1) → ℝ)
    (bad : Set (addresses C τ P N j)) {s K r gain : ℝ} (kp : 0≤K) (rp : 0<r) (gp : 0≤gain)
    (frost : ∀ i t h,0<h → conditional (C i).sys (C i).q n (P i).rule (Metric.ball t h)≤ENNReal.ofReal (K*h^s))
    (good : ∀ v∈keptPrefix C τ P N j a b,v∉bad → ∀ E,MeasurableSet E →
      let η := (cutTail C τ hτ P N j).map (fun x => sumLog (place C τ P N j v x))
      (η ∗ centeredBox (r/2)).real E≤(η ∗ centeredBox r).real E+gain)
    {E : Set ℝ} (mE : MeasurableSet E) :
    let μ := ((inputProducts C (pathStreams C P)).restrict (rectangle a b)).map sumLog
    let δ := 2*(k+1:ℕ)*K*(2*(cutHeight τ N j*coordBudget C^2))^s
    (μ ∗ centeredBox (r/2)).real E≤(μ ∗ centeredBox r).real E+(gain+(cutPrefix C τ P N j).real bad+2*δ) := by
  classical
  let p := cutPrefix C τ P N j
  let q := cutTail C τ hτ P N j
  let X := cutLift C τ P N j
  let Y := fun z : addresses C τ P N j × (Fin (k+1) → ℝ) => center C τ P N j z.1
  let A := X ⁻¹' rectangle a b
  let S := keptPrefix C τ P N j a b
  let h := cutHeight τ N j*coordBudget C^2
  let δ := 2*((k+1:ℕ):ℝ)*K*(2*h)^s
  have Ki := (zero_lt_one.trans_le (coordBudget_one C))
  have hp : 0<h := mul_pos (Real.exp_pos _) (sq_pos_of_pos Ki)
  have dp : 0≤δ := by dsimp [δ]; positivity
  have law := cut_sample C τ hτ P N j geo
  have face := face_error (p.prod q) (fun i => conditional (C i).sys (C i).q n (P i).rule) X Y law a b hp kp
    (cut_close C τ hτ P N j geo) frost
  have boundary : (p.prod q) {z | ¬(z∈A ↔ z.1∈S.toFinite.toFinset)}≤ENNReal.ofReal δ := by
    simpa only [Set.Finite.mem_toFinset,Fintype.card_fin,δ,S,A,X,Y,keptPrefix,Set.mem_preimage] using face
  have onestep := local_mixture_step p q A S.toFinite.toFinset bad.toFinite.toFinset (sumLog ∘ X) (measurable_sumLog.comp law.measurable)
    rp gp dp boundary (by
      intro v inc ok E mE
      simp only [Set.Finite.mem_toFinset] at inc ok
      exact good v inc ok E mE) mE
  have ml := (rectangle_open a b).measurableSet
  have ident : ((p.prod q).restrict A).map (sumLog ∘ X)=((inputProducts C (pathStreams C P)).restrict (rectangle a b)).map sumLog := by
    rw [← law.map_eq,Measure.restrict_map law.measurable ml,Measure.map_map measurable_sumLog law.measurable]
  simpa only [ident,Set.Finite.coe_toFinset] using onestep

end
end BanajiYu.Signed.RealClock
#print axioms BanajiYu.Signed.RealClock.cut_sample
#print axioms BanajiYu.Signed.RealClock.cut_close
#print axioms BanajiYu.Signed.RealClock.true_local_step
