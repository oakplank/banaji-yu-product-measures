import ProductCutBounds
import BoxBands

/-! For two independent original coordinates, sparse frequency covers
bound the total weight of private prefixes with simultaneous peaks. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix Peaks RealClock Thin Continue45
open scoped ENNReal BigOperators
noncomputable section

def bothPeaks {J : Type*} (S : Set J) (α β : J → ℝ) (ν σ : Measure ℝ) (V T v : ℝ) :=
  {z | z∈S ∧ ∃ t∈frequencyAnnulus V T,v<‖charFun ν (α z*t)‖ ∧ v<‖charFun σ (β z*t)‖}

theorem peak_radius {D amin L W Z c e V a : ℝ} (dp : 0≤D) (ap : 0<amin) (al : amin≤|a|)
    (lp : 0≤L) (wp : 0≤W) (zp : 0≤Z) (cp : 0<c) (ep : 0≤e) (vp : 0<V) :
    D/|a| *(2*(L*W+Z)/(c*V)+e/V)≤((D/amin)*(2*(L*W+Z)/c+e))/V := by
  have nn : 0≤2*(L*W+Z)/c+e := by positivity
  calc
    _ = ((D/|a|)*(2*(L*W+Z)/c+e))/V := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left dp ap al) nn) vp.le

variable {k n : ℕ} (C : Fin k → RealClock.Coordinate n) (r : Streams C) (m : Fin k → ℕ)
abbrev PrivateAddresses := (i : Fin k) → PrefixAt C m i

theorem two_swap_prefix_mass (G₀ : ∀ i,SwapGeometry (C i).sys n) {i j : Fin k} (ne : i≠j)
    (S : Set (PrivateAddresses C m)) (α β : PrivateAddresses C m → ℝ) (ν σ : Measure ℝ)
    (F G : Finset ℝ) {a amin D L W Z c e V T v d K s : ℝ}
    (ap : 0<amin) (al : amin≤|a|) (dp : 0≤D) (lp : 0≤L) (wp : 0≤W) (zp : 0≤Z)
    (cp : 0<c) (ep : 0≤e) (vp : 0<V)
    (width : W≤c*V/2)
    (coeff : ∀ z∈S,c≤|α z| ∧ |α z|≤d ∧ |β z|≤d ∧ |β z/α z|≤L)
    (first : ∀ t,|t|≤d*T → v<‖charFun ν t‖ → ∃ z∈F,|t-z|≤W)
    (second : ∀ t,|t|≤d*T → v<‖charFun σ t‖ → ∃ z∈G,|t-z|≤Z)
    (approx : ∀ᵐ z ∂(PrefixLaw C m).prod (inputProducts C (shiftedStreams C r m)),z.1∈S →
      let X := placeAddress C r m z.1 z.2
      X j≠0 ∧ |X j|≤D ∧ |β z.1/α z.1-a*X i/X j|≤e/V)
    (frost : ∀ t h,0<h → conditional (C i).sys (C i).q n (r i) (Metric.ball t h)≤ENNReal.ofReal (K*h^s)) :
    let A := (D/amin)*(2*(L*W+Z)/c+e)+1
    PrefixLaw C m (bothPeaks S α β ν σ V T v)≤ENNReal.ofReal ((F.card:ℝ)*G.card*K*(A/V)^s) := by
  let A := (D/amin)*(2*(L*W+Z)/c+e)+1
  have pa : 0<A := by dsimp [A]; positivity
  have fa : 0≤(F.card:ℝ) := Nat.cast_nonneg _
  have ga : 0≤(G.card:ℝ) := Nat.cast_nonneg _
  have aa : a≠0 := abs_pos.mp (ap.trans_le al)
  have hit (z) (h : z∈bothPeaks S α β ν σ V T v) : |β z/α z|≤L ∧ ∃ p : ℝ,c*V≤|p| ∧
      (∃ a∈F,|p-a|≤W) ∧ (∃ b∈G,|(β z/α z)*p-b|≤Z) := by
    obtain ⟨inc,t,ht,h1,h2⟩ := h
    obtain ⟨lo,hi,hb,rho⟩ := coeff z inc
    have dn : 0≤d := (abs_nonneg _).trans hi
    have an : α z≠0 := abs_pos.mp (cp.trans_le lo)
    refine ⟨rho,α z*t,?_,first _ ?_ h1,?_⟩
    · rw [abs_mul]; exact mul_le_mul lo ht.1 vp.le (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul hi ht.2.le (abs_nonneg _) dn
    · rw [show β z/α z*(α z*t)=β z*t by field_simp]
      apply second _ _ h2
      rw [abs_mul]; exact mul_le_mul hb ht.2.le (abs_nonneg _) dn
  have cover := bad_prefix_mass (M := ENNReal.ofReal (K*(A/V)^s)) C r m G₀ ne (bothPeaks S α β ν σ V T v) F G (fun z => β z/α z)
    aa (mul_pos cp vp) width (approx.mono (fun z az hz => az hz.1)) hit
  have ball (t : ℝ) : conditional (C i).sys (C i).q n (r i)
      {x | |x-t|≤D/|a| *(2*(L*W+Z)/(c*V)+e/V)}≤ENNReal.ofReal (K*(A/V)^s) := by
    apply le_trans _ (frost t (A/V) (div_pos pa vp))
    apply measure_mono
    intro x hx
    apply Metric.mem_ball.mpr
    rw [Real.dist_eq]
    exact ((show |x-t|≤_ from hx).trans (peak_radius dp ap al lp wp zp cp ep vp)).trans_lt
      ((div_lt_div_iff_of_pos_right vp).mpr (by dsimp [A]; linarith))
  apply (cover ball).trans_eq
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul fa,
    ← ENNReal.ofReal_mul (mul_nonneg fa ga)]
  congr 1
  ring

end
end BanajiYu.Signed.Coding
#print axioms BanajiYu.Signed.Coding.two_swap_prefix_mass
