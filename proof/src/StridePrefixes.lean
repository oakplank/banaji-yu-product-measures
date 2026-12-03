import SignedClocks

/-! Unpack the dependent stride tuples of the pinned entropy theorem into completed
physical blocks. The clock cut is shared by both histories. -/

namespace BanajiYu.Signed
open Finset Prefix Set

noncomputable section

structure Coordinate (n : ℕ) (g : ℝ) where
  size : ℕ
  sys : System (Fin size)
  lattice : Lattice sys n g
  q : ℕ
  margin : sys.hi-sys.lo+2 ≤ (q : ℝ)

variable {k n : ℕ} {g : ℝ} (C : Fin k → Coordinate n g)
abbrev Paths := (i : Fin k) → Path (C i).lattice
variable (P : Paths C) (p : ℕ)
abbrev Letter (i : Fin k) (r : ℕ) := Choice (C i).sys (C i).q ((P i).rule r)
abbrev cuts (i : Fin k) := cut (P i) p
abbrev Tuple (j : ℕ) := Prefix.StrideTuple (Letter C P) (cuts C P p) j
abbrev Prefixes (m : ℕ) := (j : Fin m) → Tuple C P p j
abbrev Histories := (i : Fin k) → History (q := (C i).q) (P i)

def digit (e : Fin k → ℝ) := Prefix.strideDigit (cuts C P p) ((p:ℝ)*g) e
  (fun i => ageTime (P i)) (fun i => duration (P i))
  (fun i r => translation (q := (C i).q) (P i) r)

def realizes {m : ℕ} (w : Prefixes C P p m) (u : Histories C P) : Prop :=
  ∀ (j : Fin m) i (a : Fin (cuts C P p i (j+1) - cuts C P p i j)),
    u i (cuts C P p i j + a) = w j i a

theorem chunkIndex_injective (c : ℕ → ℕ) (hc : Monotone c) (m : ℕ) :
    Function.Injective (fun z : (j : Fin m) × Fin (c (j+1)-c j) => c z.1 + z.2) := by
  rintro ⟨j,a⟩ ⟨l,b⟩ h
  change c j + a = c l + b at h
  have ordered (j l : Fin m) (a : Fin (c (j+1)-c j)) (hjl : j < l) : c j + a < c l := by
    have hle := hc (show (j:ℕ)+1 ≤ l by exact hjl)
    have ha := a.isLt
    omega
  have hjl : j = l := by
    rcases lt_trichotomy j l with hl|hl|hl
    · have := ordered j l a hl
      omega
    · exact hl
    · have := ordered l j b hl
      omega
  subst l
  have hv : a = b := Fin.ext (Nat.add_left_cancel h)
  cases hv
  rfl

theorem exists_realization {m : ℕ} (w : Prefixes C P p m) : ∃ u, realizes C P p w u := by
  classical
  have per (i : Fin k) : ∃ u : History (q := (C i).q) (P i),
      ∀ (j : Fin m) (a : Fin (cuts C P p i (j+1)-cuts C P p i j)),
        u (cuts C P p i j+a) = w j i a := by
    let c := cuts C P p i
    let pos := fun z : (j : Fin m) × Fin (c (j+1)-c j) => c z.1 + z.2
    let raw := fun z : (j : Fin m) × Fin (c (j+1)-c j) => (w z.1 i z.2).val
    let f := Function.extend pos raw (fun r => ((P i).rule r).thick)
    let u : History (q := (C i).q) (P i) := fun r =>
      if h : label (C i).sys (C i).q (f r) = label (C i).sys (C i).q ((P i).rule r).thick
      then ⟨f r,h⟩ else reference _ _ _
    refine ⟨u, ?_⟩
    intro j a
    have hf : f (c j+a) = (w j i a).val :=
      (chunkIndex_injective c (cut_mono _ _) m).extend_apply raw _ ⟨j,a⟩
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

theorem sum_chunks (c : ℕ → ℕ) (hz : c 0 = 0) (hc : Monotone c) (m : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin m, ∑ a : Fin (c (j+1)-c j), f (c j+a)) = ∑ r ∈ range (c m), f r := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ a : Fin (c (j+1)-c j), f (c j+a))]
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    rw [sum_range_succ, ih, Fin.sum_univ_eq_sum_range (fun a => f (c m+a)), ← sum_range_add,
      Nat.add_sub_of_le (hc (Nat.le_succ m))]

def oneSum (u : Histories C P) (m : ℕ) (i : Fin k) :=
  sign (P i)*Real.exp (ageTime (P i)) * ∑ r ∈ range (cuts C P p i m),
    weight (P i) r * thickOffset (S := (C i).sys) ((P i).rule r) (u i r).val

theorem prefix_eq_sum {m : ℕ} (e : Fin k → ℝ) (w : Prefixes C P p m) (u : Histories C P)
    (hw : realizes C P p w u) :
    Prefix.prefixValue (Real.exp (-((p:ℝ)*g))) (digit C P p e) m w =
      ∑ i, e i * oneSum C P p u m i := by
  rw [digit, Prefix.prefixValue_eq_physical, sum_comm]
  apply sum_congr rfl
  intro i _
  let term := fun r => e i * (sign (P i)*Real.exp (ageTime (P i)) *
    (weight (P i) r * thickOffset (S := (C i).sys) ((P i).rule r) (u i r).val))
  calc
    _ = ∑ j : Fin m, ∑ a : Fin (cuts C P p i (j+1)-cuts C P p i j),
        term (cuts C P p i j+a) := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro a _
      rw [← hw j i a, mul_assoc, signed_amplitude]
    _ = _ := by
      rw [sum_chunks _ (cut_zero _ _) (cut_mono _ _)]
      simp only [term, oneSum, Finset.mul_sum]

def displacement (u v : Histories C P) (m : ℕ) (i : Fin k) :=
  sign (P i)*Real.exp (ageTime (P i)) *
    (endpoint (chosen (P i) (u i)) 0 (cuts C P p i m) (C i).sys.lo -
     endpoint (chosen (P i) (v i)) 0 (cuts C P p i m) (C i).sys.lo)

theorem prefix_difference {m : ℕ} (e : Fin k → ℝ) (w z : Prefixes C P p m)
    (u v : Histories C P) (hw : realizes C P p w u) (hz : realizes C P p z v) :
    Prefix.prefixValue (Real.exp (-((p:ℝ)*g))) (digit C P p e) m w -
    Prefix.prefixValue (Real.exp (-((p:ℝ)*g))) (digit C P p e) m z =
      ∑ i, displacement C P p u v m i * e i := by
  rw [prefix_eq_sum C P p e w u hw, prefix_eq_sum C P p e z v hz, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := difference_sum (P i) (u i) (v i) 0 (cuts C P p i m) (C i).sys.lo
  have atZero (f : History (q := (C i).q) (P i)) (t : ℕ) :
      (f (0+t)).val = (f t).val := congrArg (fun j => (f j).val) (Nat.zero_add t)
  simp only [weight_zero, atZero, Nat.zero_add, one_mul, mul_sub, sum_sub_distrib] at h
  simp only [displacement, h, oneSum]
  ring

theorem coordinate_gap (hg : 0 < g) {m : ℕ} {w z : Prefixes C P p m}
    (hne : w ≠ z) (u v : Histories C P) (hw : realizes C P p w u) (hz : realizes C P p z v) :
    ∃ i, Real.exp (-((p:ℝ)*g)*(m:ℝ)) ≤ |displacement C P p u v m i| := by
  have which : ∃ i, ∃ r < cuts C P p i m, u i r ≠ v i r := by
    by_contra! h
    apply hne
    funext j i a
    rw [← hw, ← hz]
    apply h
    have hend := cut_mono (P i) p (show (j:ℕ)+1 ≤ m by exact j.isLt)
    have ha := a.isLt
    change cuts C P p i (j+1) ≤ cuts C P p i m at hend
    omega
  obtain ⟨i,hi⟩ := which
  refine ⟨i, ?_⟩
  have sep := endpoints_separated (P i) (C i).margin (u i) (v i) 0 (cuts C P p i m)
    (x := (C i).sys.lo) ⟨le_rfl, (C i).sys.hull⟩ (by
      obtain ⟨r,hr,ne⟩ := hi
      exact ⟨r,hr,(congrArg (fun j => u i j ≠ v i j) (Nat.zero_add r)).mpr ne⟩)
  simp only [Nat.zero_add, weight_zero, abs_one, one_mul] at sep
  simp only [displacement, abs_mul, sign_abs, one_mul, Real.abs_exp]
  apply le_trans _ (mul_le_mul_of_nonneg_left sep (Real.exp_pos _).le)
  rw [weight_abs, ← Real.exp_add, Real.exp_le_exp]
  linarith [(real_cut_spec (P i) hg p m).1]

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.exists_realization
#print axioms BanajiYu.Signed.prefix_difference
#print axioms BanajiYu.Signed.coordinate_gap
