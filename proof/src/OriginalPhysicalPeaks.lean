import OriginalSparseChunks
import OriginalThinPresentation

/-! Sparse peaks at every real physical frequency scale on a typical
original path. The cutoff can move proportionally to the logarithm
of the frequency, with an arbitrary fixed proportionality constant. -/
namespace BanajiYu.Signed.Peaks
open Finset Filter MeasureTheory ProbabilityTheory Thin Prefix RealClock
open scoped BigOperators ENNReal Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {n : ℕ} (S : System ι)

def PhysicalPeaks (w : ℕ → Rule ι n) : Prop :=
  ∀ δ > (0:ℝ),∃ c W : ℝ,0<c ∧ 0<W ∧ ∀ D > (0:ℝ),∃ K : ℝ,0≤K ∧
    ∀ A : ℝ,0≤A → ∀ᶠ cut : ℕ in atTop,∀ U : ℝ,1≤U → (cut:ℝ) ≤ A*Real.log U →
      ∃ F : Finset ℝ,(F.card:ℝ) ≤ K*U^δ ∧
        ∀ t : ℝ,|t| ≤ D*U → U^(-c) < ‖charFun (thinTail S w cut) t‖ → ∃ z∈F,|t-z| ≤ W

omit [Fintype ι] in
theorem physical_peaks_of_chunks (w : ℕ → Rule ι n) (h : ChunkPeaks S w) : PhysicalPeaks S w := by
  intro δ hd
  let b := Real.log 4
  have bp : 0<b := Real.log_pos (by norm_num)
  obtain ⟨m,hm,c,W,hc,hW,all⟩ := h (δ*b) (mul_pos hd bp)
  let T := (m:ℝ)*b
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have tp : 0<T := mul_pos mp bp
  refine ⟨c/T,W,div_pos hc tp,hW,?_⟩
  intro D hD
  obtain ⟨K,hK,cover⟩ := all D hD
  refine ⟨K*Real.exp (δ*T),mul_nonneg hK (Real.exp_pos _).le,?_⟩
  intro A hA
  let A' := A*b+1
  have Ap : 0≤A' := by dsimp [A']; positivity
  filter_upwards [cover A' Ap] with cut full
  intro U hU bound
  have up : 0<U := zero_lt_one.trans_le hU
  let l := Real.log U
  have lp : 0≤l := Real.log_nonneg hU
  let L := ⌊l/T⌋₊+1
  have Lp : 0<L := Nat.succ_pos _
  have lo : l ≤ (L:ℝ)*T := (div_le_iff₀ tp).mp (by simpa only [L,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (l/T)).le)
  have hi : (L:ℝ)*T ≤ l+T := by
    have hl := (le_div_iff₀ tp).mp (Nat.floor_le (div_nonneg lp tp.le))
    dsimp only [L]
    push_cast
    linarith
  have ct : ((cut/m:ℕ):ℝ)*(m:ℝ) ≤ cut := by exact_mod_cast Nat.div_mul_le_self cut m
  have ls : ((cut/m:ℕ):ℝ) ≤ A*b*L := by
    apply (mul_le_mul_iff_left₀ mp).mp
    change (cut:ℝ) ≤ A*l at bound
    dsimp only [T] at lo
    nlinarith only [ct,bound,mul_le_mul_of_nonneg_left lo hA]
  have win : ((cut/m+1:ℕ):ℝ) ≤ A'*(L+1) := by
    dsimp only [A']
    push_cast
    nlinarith only [ls,mul_nonneg hA bp.le,(Nat.cast_nonneg L : 0≤(L:ℝ))]
  obtain ⟨F,count,good⟩ := full L Lp win
  have scale : U ≤ (4:ℝ)^(m*L) := by
    rw [← Real.exp_log up]
    calc
      _ ≤ Real.exp ((L:ℝ)*T) := Real.exp_le_exp.mpr lo
      _ = _ := by
        rw [show (L:ℝ)*T=(↑(m*L):ℝ)*Real.log 4 by dsimp [T,b]; push_cast; ring,Real.exp_nat_mul,Real.exp_log (by norm_num : 0<(4:ℝ))]
  have loss : Real.exp (-c*L) ≤ U^(-(c/T)) := by
    rw [Real.rpow_def_of_pos up]
    apply Real.exp_le_exp.mpr
    change -c*L ≤ l* -(c/T)
    have eqn : l* -(c/T)=(-c*l)/T := by ring
    rw [eqn,le_div_iff₀ tp]
    nlinarith only [mul_le_mul_of_nonneg_left lo hc.le]
  refine ⟨F,count.trans ?_,fun t bt ht => good t (bt.trans (mul_le_mul_of_nonneg_left scale hD.le)) (loss.trans_lt ht)⟩
  rw [mul_assoc K (Real.exp (δ*T)),Real.rpow_def_of_pos up,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.exp_le_exp.mpr
  change δ*b*m*L ≤ δ*T+l*δ
  dsimp only [T] at *
  nlinarith only [mul_le_mul_of_nonneg_left hi hd.le]

theorem original_physical_peaks (G : SwapGeometry S n) (q : PMF (Rule ι n)) (v : Rule ι n)
    (pos : 0<q v) (moved : flipShift S v.thin ≠ 0) : ∀ᵐ w ∂stationaryCoordinate S q,PhysicalPeaks S w.rule := by
  filter_upwards [original_sparse_chunks S G q v pos moved] with w hw
  exact physical_peaks_of_chunks S w.rule hw

variable {k : ℕ} {μ : Fin k → Measure ℝ} (A : ∀ i,Presentation (μ i))

theorem actual_peaks (positive : ∀ i,0 < lowerCorrelationDimension (μ i)) :
    ∀ᶠ m : ℕ in atTop,
      let C := coordinates A m
      ∀ᵐ w ∂stationaryPaths C (weights A m),∀ i,PhysicalPeaks (C i).sys (w i).rule := by
  filter_upwards [actual_thin_coordinates A positive,eventually_all.mpr (fun i => original_coordinate_branch A i (d := 0) le_rfl (positive i))] with m marks branch
  let C := coordinates A m
  let p := weights A m
  apply ae_all_iff.mpr
  intro i
  have pos : 0 < meanReward C p i := by
    have h := (lt_div_iff₀ (meanRoof_pos C p i)).mp (branch i)
    simpa only [zero_mul] using h
  obtain ⟨a,b,ne⟩ := original_noncommuting C p i pos
  let v : Rule (Fin (C i).size) m := ⟨![a,b],fun _ => a⟩
  have moved : flipShift (C i).sys v.thin ≠ 0 := neg_ne_zero.mpr ne
  have pw (a : Fin (C i).size) : 0 < p i a := ENNReal.coe_pos.mpr ((A i).positive a)
  have good := original_physical_peaks (C i).sys (Classical.choice (marks.1 i)) (rawRuleLaw (p i) m) v
    (raw_positive (p i) pw v) moved
  exact (measurePreserving_eval (fun j => stationaryCoordinate (C j).sys (rawRuleLaw (p j) m)) i).quasiMeasurePreserving.ae good

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.physical_peaks_of_chunks
#print axioms BanajiYu.Signed.Peaks.actual_peaks
