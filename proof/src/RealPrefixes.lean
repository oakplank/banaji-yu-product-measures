import RealEndpoints
import StridePrefixes

/-! Actual real stopping times group the retired original words into physical
steps. Every pair of distinct tuples differs by at least the elapsed physical
scale in one coordinate. The signs and the nonzero initial ages stay in the sums. -/
namespace BanajiYu.Signed.RealClock
open Finset Prefix Set
noncomputable section

structure Coordinate (_n : ℕ) where
  size : ℕ
  sys : System (Fin size)
  q : ℕ
  margin : sys.hi-sys.lo+2 ≤ (q : ℝ)

variable {k n : ℕ} (C : Fin k → Coordinate n)
abbrev Paths := (i : Fin k) → State (C i).sys n
variable (P : Paths C) (τ : ℝ)
abbrev Letter (i : Fin k) (r : ℕ) := Choice (C i).sys (C i).q ((P i).rule r)
abbrev cuts (i : Fin k) (j : ℕ) := cut (P i) (j*τ)
abbrev Tuple (j : ℕ) := Prefix.StrideTuple (Letter C P) (cuts C P τ) j
abbrev Prefixes (m : ℕ) := (j : Fin m) → Tuple C P τ j
abbrev Histories := (i : Fin k) → History (q := (C i).q) (P i)

def digit (e : Fin k → ℝ) := Prefix.strideDigit (cuts C P τ) τ e
  (fun i => (P i).age) (fun i r => roof (C i).sys ((P i).rule r))
  (fun i r => translation (q := (C i).q) (P i) r)

def realizes {m : ℕ} (w : Prefixes C P τ m) (u : Histories C P) : Prop :=
  ∀ (j : Fin m) i (a : Fin (cuts C P τ i (j+1) - cuts C P τ i j)),
    u i (cuts C P τ i j + a) = w j i a

theorem cuts_mono (hτ : 0≤τ) (i : Fin k) : Monotone (cuts C P τ i) := by
  intro a b h
  exact cut_mono _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hτ)

theorem cuts_zero (i : Fin k) : cuts C P τ i 0 = 0 := by simp only [cuts,Nat.cast_zero,zero_mul,cut_zero]

theorem exists_realization (hτ : 0≤τ) {m : ℕ} (w : Prefixes C P τ m) : ∃ u, realizes C P τ w u := by
  classical
  have per (i : Fin k) : ∃ u : History (q := (C i).q) (P i),
      ∀ (j : Fin m) (a : Fin (cuts C P τ i (j+1)-cuts C P τ i j)),
        u (cuts C P τ i j+a) = w j i a := by
    let c := cuts C P τ i
    let pos := fun z : (j : Fin m) × Fin (c (j+1)-c j) => c z.1 + z.2
    let raw := fun z : (j : Fin m) × Fin (c (j+1)-c j) => (w z.1 i z.2).val
    let f := Function.extend pos raw (fun r => ((P i).rule r).thick)
    let u : History (q := (C i).q) (P i) := fun r =>
      if h : label (C i).sys (C i).q (f r) = label (C i).sys (C i).q ((P i).rule r).thick
      then ⟨f r,h⟩ else reference _ _ _
    refine ⟨u, ?_⟩
    intro j a
    have hf : f (c j+a) = (w j i a).val :=
      (Signed.chunkIndex_injective c (cuts_mono C P τ hτ i) m).extend_apply raw _ ⟨j,a⟩
    have hl : label (C i).sys (C i).q (f (c j+a)) =
        label (C i).sys (C i).q ((P i).rule (c j+a)).thick := by
      rw [hf]
      exact (w j i a).2
    apply Subtype.ext
    change (u (c j+a)).val = _
    dsimp only [u]
    erw [dite_eq_left hl]
    exact hf
  choose u hu using per
  exact ⟨u, fun j i => hu i j⟩

def oneSum (u : Histories C P) (m : ℕ) (i : Fin k) :=
  sign (P i)*Real.exp ((P i).age) * ∑ r ∈ range (cuts C P τ i m),
    weight (P i) r * thickOffset (S := (C i).sys) ((P i).rule r) (u i r).val

theorem prefix_eq_sum (hτ : 0≤τ) {m : ℕ} (e : Fin k → ℝ) (w : Prefixes C P τ m) (u : Histories C P)
    (hw : realizes C P τ w u) :
    Prefix.prefixValue (Real.exp (-τ)) (digit C P τ e) m w =
      ∑ i, e i * oneSum C P τ u m i := by
  rw [digit, Prefix.prefixValue_eq_physical, sum_comm]
  apply sum_congr rfl
  intro i _
  let term := fun r => e i * (sign (P i)*Real.exp ((P i).age) *
    (weight (P i) r * thickOffset (S := (C i).sys) ((P i).rule r) (u i r).val))
  calc
    _ = ∑ j : Fin m, ∑ a : Fin (cuts C P τ i (j+1)-cuts C P τ i j),
        term (cuts C P τ i j+a) := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro a _
      rw [← hw j i a,mul_assoc]
      exact congrArg (e i * ·) (signed_amplitude (P i) _ _)
    _ = _ := by
      rw [sum_chunks _ (cuts_zero C P τ i) (cuts_mono C P τ hτ i)]
      simp only [term, oneSum, Finset.mul_sum]

def displacement (u v : Histories C P) (m : ℕ) (i : Fin k) :=
  sign (P i)*Real.exp ((P i).age) *
    (endpoint (chosen (P i) (u i)) 0 (cuts C P τ i m) (C i).sys.lo -
     endpoint (chosen (P i) (v i)) 0 (cuts C P τ i m) (C i).sys.lo)

theorem prefix_difference (hτ : 0≤τ) {m : ℕ} (e : Fin k → ℝ) (w z : Prefixes C P τ m)
    (u v : Histories C P) (hw : realizes C P τ w u) (hz : realizes C P τ z v) :
    Prefix.prefixValue (Real.exp (-τ)) (digit C P τ e) m w -
    Prefix.prefixValue (Real.exp (-τ)) (digit C P τ e) m z =
      ∑ i, displacement C P τ u v m i * e i := by
  rw [prefix_eq_sum C P τ hτ e w u hw, prefix_eq_sum C P τ hτ e z v hz, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := difference_sum (P i) (u i) (v i) 0 (cuts C P τ i m) (C i).sys.lo
  have atZero (f : History (q := (C i).q) (P i)) (t : ℕ) :
      (f (0+t)).val = (f t).val := congrArg (fun j => (f j).val) (Nat.zero_add t)
  simp only [weight_zero, atZero, Nat.zero_add, one_mul, mul_sub, sum_sub_distrib] at h
  simp only [displacement, h, oneSum]
  ring

theorem coordinate_gap (hτ : 0≤τ) {m : ℕ} {w z : Prefixes C P τ m}
    (hne : w ≠ z) (u v : Histories C P) (hw : realizes C P τ w u) (hz : realizes C P τ z v) :
    ∃ i, Real.exp (-τ*(m:ℝ)) ≤ |displacement C P τ u v m i| := by
  have which : ∃ i, ∃ r < cuts C P τ i m, u i r ≠ v i r := by
    by_contra! h
    apply hne
    funext j i a
    rw [← hw, ← hz]
    apply h
    have hend := cuts_mono C P τ hτ i (show (j:ℕ)+1 ≤ m by exact j.isLt)
    have ha := a.isLt
    change cuts C P τ i (j+1) ≤ cuts C P τ i m at hend
    omega
  obtain ⟨i,hi⟩ := which
  refine ⟨i, ?_⟩
  have bound := completion_gap (P i) (C i).margin (u i) (v i) (m*τ) (mul_nonneg (Nat.cast_nonneg m) hτ) hi
  simpa only [neg_mul,mul_comm (m:ℝ) τ,displacement,cuts] using bound

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.exists_realization
#print axioms BanajiYu.Signed.RealClock.prefix_difference
#print axioms BanajiYu.Signed.RealClock.coordinate_gap
