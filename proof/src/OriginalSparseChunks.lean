import OriginalChunkPeaks

/-! Typical original raw paths have a power-saving high-frequency
exceptional cover in every late proportional window of complete chunks. -/
namespace BanajiYu.Signed.Peaks
open Finset Set Filter MeasureTheory ProbabilityTheory Thin Prefix RealClock
open scoped BigOperators ENNReal Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {n : ℕ} (S : System ι)

def ChunkPeaks (w : ℕ → Rule ι n) : Prop :=
  ∀ ε > (0:ℝ),∃ h : ℕ,0<h ∧ ∃ c W : ℝ,0<c ∧ 0<W ∧ ∀ D > (0:ℝ),∃ K : ℝ,0≤K ∧
    ∀ A : ℝ,0≤A → ∀ᶠ cut : ℕ in atTop,∀ L : ℕ,0<L → ((cut/h+1:ℕ):ℝ) ≤ A*(L+1) →
      ∃ F : Finset ℝ,(F.card:ℝ) ≤ K*Real.exp (ε*h*L) ∧
        ∀ t : ℝ,|t| ≤ D*(4:ℝ)^(h*L) → Real.exp (-c*L) < ‖charFun (thinTail S w cut) t‖ →
          ∃ z∈F,|t-z| ≤ W

theorem original_sparse_chunks (G : SwapGeometry S n) (q : PMF (Rule ι n)) (v : Rule ι n)
    (pos : 0<q v) (moved : flipShift S v.thin ≠ 0) : ∀ᵐ w ∂stationaryCoordinate S q,ChunkPeaks S w.rule := by
  classical
  filter_upwards [stationary_rule_ae S q (all_chunk_windows q v)] with w typical
  intro ε he
  let K := ⌈G.lower⁻¹⌉₊+2
  have k1 : 1≤K := by dsimp [K]; omega
  have kL : G.lower⁻¹ ≤ (K:ℝ) := by dsimp [K]; push_cast; linarith [Nat.le_ceil G.lower⁻¹]
  have base : 1<codeBase K := by dsimp [codeBase]; nlinarith
  obtain ⟨κ,h,kp,ks,hh,rate,budget⟩ := choose_rate (codeBase K) base (p := emptyRate q v)
    ENNReal.toReal_nonneg (emptyRate_lt q v pos) he
  let a := (G.lower^(2*h))⁻¹
  let η := 1/(4*(1+a))
  have ap : 0<a := inv_pos.mpr (pow_pos G.lower_pos _)
  have ep : 0<η := by dsimp only [η]; positivity
  have small : (1+a)*η<1/2 := by
    have p : 0<1+a := by linarith
    dsimp only [η]
    field_simp
    linarith
  have half : η<1/2 := by nlinarith [mul_nonneg ap.le ep.le]
  obtain ⟨c,cp,threshold⟩ := cosine_threshold ep half kp
  let d := anchorSize S v
  have dp : 0<d := div_pos (abs_pos.mpr moved) (mul_pos two_pos Real.pi_pos)
  let W := 1/(2*(d*G.lower^(2*h)))
  have Wp : 0<W := by dsimp only [W]; exact one_div_pos.mpr (mul_pos two_pos (mul_pos dp (pow_pos G.lower_pos _)))
  refine ⟨h,hh,c,W,cp,Wp,?_⟩
  intro D _
  let box := Finset.Icc (-⌈d*D+1⌉) ⌈d*D+1⌉
  refine ⟨(box.card:ℝ),Nat.cast_nonneg _,?_⟩
  intro A hA
  obtain ⟨J,later⟩ := eventually_atTop.mp (typical h hh.ne' A hA (κ/4) (by positivity))
  filter_upwards [eventually_ge_atTop (J*h)] with cut late
  intro L hL window
  let Q := (range (L+1) \ markSet w.rule v h (cut/h+1) L).card
  let r := ⌊κ*L⌋₊
  have Jle := (Nat.le_div_iff_mul_le hh).mpr late
  have qm := later (cut/h+1) (by omega) (L+1) (by exact_mod_cast window)
  rw [← missing_count] at qm
  have lp : (1:ℝ) ≤ L := by exact_mod_cast hL
  have qs : (Q:ℝ) ≤ κ*L := by
    change (Q:ℝ) ≤ (↑(L+1):ℝ)*(emptyRate q v^h+κ/4) at qm
    push_cast at qm
    nlinarith only [qm,mul_le_mul_of_nonneg_left rate (show 0≤(L:ℝ)+1 by positivity),mul_le_mul_of_nonneg_left lp kp.le]
  have rs : (r:ℝ) ≤ κ*L := Nat.floor_le (mul_nonneg kp.le (Nat.cast_nonneg L))
  have few : 2*(Q+r) ≤ L := by
    have : 2*((Q:ℝ)+r) ≤ L := by nlinarith only [qs,rs,mul_le_mul_of_nonneg_right ks (Nat.cast_nonneg L)]
    exact_mod_cast this
  obtain ⟨F,count,cover⟩ := raw_chunk_cover S G v moved w.rule hh cut L Q r K kL ep.le half.le small le_rfl few (D := D)
  refine ⟨F,?_,fun t bt peak => cover t bt ((threshold L).trans_lt peak)⟩
  have sub := count_budget base.le (transition_card K h k1 hh) qs rs budget
  change F.card ≤ box.card*(2^L*(Finset.Icc (-(roundBudget K h:ℤ)) (roundBudget K h)).card^(2*(Q+r))) at count
  exact (show (F.card:ℝ) ≤ (box.card:ℝ)*((2^L*(Finset.Icc (-(roundBudget K h:ℤ)) (roundBudget K h)).card^(2*(Q+r)):ℕ):ℝ) by exact_mod_cast count).trans
    (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg _))

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.original_sparse_chunks
