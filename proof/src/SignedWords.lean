import Mathlib.Tactic

/-! Original signed words, including several different words at the same affine map.
The fiber is computed from the actual type, physical cell residue, bucket and rank. -/

namespace BanajiYu.Signed
open Finset Set

noncomputable section

structure Aff where
  scale : ℝ
  shift : ℝ

def Aff.eval (f : Aff) (x : ℝ) := f.shift + f.scale * x

/-- First f, then g in the symbolic address: the map is f ∘ g. -/
def Aff.outer (f g : Aff) : Aff := ⟨f.scale * g.scale, f.eval g.shift⟩

theorem Aff.eval_outer (f g : Aff) (x : ℝ) :
    (f.outer g).eval x = f.eval (g.eval x) := by
  simp only [outer, eval]
  ring

structure System (ι : Type*) where
  map : ι → Aff
  lo : ℝ
  hi : ℝ
  hull : lo ≤ hi
  nonzero : ∀ i, (map i).scale ≠ 0
  contract : ∀ i, |(map i).scale| < 1
  stable : ∀ i x, x ∈ Icc lo hi → (map i).eval x ∈ Icc lo hi

variable {ι : Type*} (S : System ι)

def composition : List ι → Aff
  | [] => ⟨1, 0⟩
  | i :: rest => (S.map i).outer (composition rest)

theorem composition_mem (l : List ι) {x : ℝ} (hx : x ∈ Icc S.lo S.hi) :
    (composition S l).eval x ∈ Icc S.lo S.hi := by
  induction l with
  | nil => simpa [composition, Aff.eval] using hx
  | cons i l ih => exact (Aff.eval_outer _ _ _).symm ▸ S.stable i _ ih

theorem composition_scale (l : List ι) :
    (composition S l).scale = (l.map fun i => (S.map i).scale).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [composition, Aff.outer, ih]

theorem scale_ne (l : List ι) : (composition S l).scale ≠ 0 := by
  induction l with
  | nil => norm_num [composition]
  | cons i l ih => exact mul_ne_zero (S.nonzero i) ih

theorem scale_le_one (l : List ι) : |(composition S l).scale| ≤ 1 := by
  induction l with
  | nil => norm_num [composition]
  | cons i l ih =>
    change |(S.map i).scale * (composition S l).scale| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (S.contract i).le).trans ih

abbrev Word (ι : Type*) (n : ℕ) := Fin n → ι

def kind {n : ℕ} (w : Word ι n) : Multiset ι := (List.ofFn w : List ι)
def wordMap {n : ℕ} (w : Word ι n) := composition S (List.ofFn w)

theorem scale_eq_of_type {n : ℕ} {u v : Word ι n} (h : kind u = kind v) :
    (wordMap S u).scale = (wordMap S v).scale := by
  change ((List.ofFn u : List ι) : Multiset ι) = List.ofFn v at h
  simp only [wordMap, composition_scale]
  exact ((Multiset.coe_eq_coe.mp h).map (fun i => (S.map i).scale)).prod_eq

def cell {n : ℕ} (w : Word ι n) : ℤ := ⌊(wordMap S w).shift / |(wordMap S w).scale|⌋

variable [Fintype ι] {n : ℕ}

/-- Count word identities in a type and physical cell, including exact overlaps. -/
def cellWords (w : Word ι n) : Finset (Word ι n) := by
  classical
  exact univ.filter (fun v => kind v = kind w ∧ cell S v = cell S w)

/-- Any fixed enumeration of the words supplies the order within each cell. -/
def number (w : Word ι n) := (Fintype.equivFin (Word ι n) w).val

def rank (w : Word ι n) : ℕ := by
  classical
  exact ((cellWords S w).filter (fun v => number v < number w)).card

structure Label (ι : Type*) where
  counts : Multiset ι
  residue : ℤ
  bucket : ℕ
  position : ℕ

def label (q : ℕ) (w : Word ι n) : Label ι :=
  ⟨kind w, cell S w % (q : ℤ), (cellWords S w).card.log2, rank S w⟩

theorem rank_unique {u v : Word ι n} (ht : kind u = kind v) (hc : cell S u = cell S v)
    (hr : rank S u = rank S v) : u = v := by
  classical
  have key : cellWords S u = cellWords S v := by simp only [cellWords, ht, hc]
  have strict {a b : Word ι n} (same : cellWords S a = cellWords S b)
      (h : number a < number b) : rank S a < rank S b := by
    rw [rank, rank, same]
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 h⟩)).2
    refine ⟨a, mem_filter.mpr ⟨?_, h⟩, ?_⟩
    · rw [← same]
      simp [cellWords]
    · simp
  have hn : number u = number v := by
    rcases lt_trichotomy (number u) (number v) with h|h|h
    · exact False.elim ((strict key h).ne hr)
    · exact h
    · exact False.elim ((strict key.symm h).ne hr.symm)
  exact (Fintype.equivFin _).injective (Fin.ext hn)

private theorem ordered_cell_gap {x y b : ℝ} {q : ℕ} (hb : 0 < b)
    (hlt : ⌊x / b⌋ < ⌊y / b⌋) (res : ⌊x / b⌋ % (q : ℤ) = ⌊y / b⌋ % (q : ℤ)) :
    ((q : ℝ) - 1)*b ≤ |x-y| := by
  have dvd : (q : ℤ) ∣ ⌊y/b⌋ - ⌊x/b⌋ := Int.modEq_iff_dvd.mp res
  have hd := Int.le_of_dvd (sub_pos.mpr hlt) dvd
  have hd' : (q : ℝ) ≤ (⌊y/b⌋ : ℝ) - (⌊x/b⌋ : ℝ) := by exact_mod_cast hd
  have hxy : (q : ℝ)-1 ≤ y/b-x/b := by
    linarith [Int.floor_le (y/b), Int.lt_floor_add_one (x/b)]
  rw [← sub_div, le_div_iff₀ hb] at hxy
  exact hxy.trans (by rw [abs_sub_comm]; exact le_abs_self _)

theorem retained_translation_gap {q : ℕ} {u v : Word ι n} (lab : label S q u = label S q v)
    (hne : u ≠ v) :
    ((q : ℝ)-1)*|(wordMap S u).scale| ≤ |(wordMap S u).shift - (wordMap S v).shift| := by
  have ht : kind u = kind v := congrArg Label.counts lab
  have hs := scale_eq_of_type S ht
  have hr : cell S u % (q : ℤ) = cell S v % (q : ℤ) := congrArg Label.residue lab
  have hc : cell S u ≠ cell S v := fun h => hne (rank_unique S ht h (congrArg Label.position lab))
  let b := |(wordMap S u).scale|
  have hb : 0 < b := abs_pos.mpr (scale_ne S _)
  have cv : cell S v = ⌊(wordMap S v).shift/b⌋ := by rw [cell, ← hs]
  rw [cv] at hr hc
  rcases lt_or_gt_of_ne hc with h|h
  · exact ordered_cell_gap hb h hr
  · rw [abs_sub_comm]
    exact ordered_cell_gap hb h hr.symm

/-- A reference word records a realized label. All words giving that label are retained.
The chosen thin representative can be any legal word of its disclosed type. -/
structure Rule (ι : Type*) (n : ℕ) where
  thin : Word ι 2
  thick : Word ι n
  deriving Fintype

def Choice (q : ℕ) (R : Rule ι n) := {w : Word ι n // label S q w = label S q R.thick}
noncomputable instance (q : ℕ) (R : Rule ι n) : Fintype (Choice S q R) := by
  classical
  unfold Choice
  infer_instance

def reference (q : ℕ) (R : Rule ι n) : Choice S q R := ⟨R.thick, rfl⟩

def full (R : Rule ι n) (w : Word ι n) : Aff := (wordMap S R.thin).outer (wordMap S w)
def slope (R : Rule ι n) := (full S R R.thick).scale

theorem full_scale {q : ℕ} {R : Rule ι n} (w : Choice S q R) :
    (full S R w.val).scale = slope S R := by
  exact congrArg ((wordMap S R.thin).scale * ·) (scale_eq_of_type S (congrArg Label.counts w.2))

omit [Fintype ι] in
theorem slope_ne (R : Rule ι n) : slope S R ≠ 0 :=
  mul_ne_zero (scale_ne S _) (scale_ne S _)

omit [Fintype ι] in
theorem slope_le_one (R : Rule ι n) : |slope S R| ≤ 1 := by
  change |(wordMap S R.thin).scale * (wordMap S R.thick).scale| ≤ 1
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (scale_le_one S _)).trans (scale_le_one S _)

omit [Fintype ι] in
theorem full_mem (R : Rule ι n) (w : Word ι n) {x : ℝ} (hx : x ∈ Icc S.lo S.hi) :
    (full S R w).eval x ∈ Icc S.lo S.hi := by
  rw [full, Aff.eval_outer]
  exact composition_mem S _ (composition_mem S _ hx)

/-- Compare two different thick choices at arbitrary legal tail points. -/
theorem first_difference {q : ℕ} (margin : S.hi-S.lo+2 ≤ (q : ℝ)) {R : Rule ι n}
    {u v : Choice S q R} (hne : u ≠ v) {x y : ℝ}
    (hx : x ∈ Icc S.lo S.hi) (hy : y ∈ Icc S.lo S.hi) :
    |slope S R| ≤ |(full S R u.val).eval x - (full S R v.val).eval y| := by
  have lab := u.2.trans v.2.symm
  have hs := scale_eq_of_type S (congrArg Label.counts lab)
  have gap := retained_translation_gap S lab (fun h => hne (Subtype.ext h))
  let a := (wordMap S u.val).scale
  let d := (wordMap S u.val).shift - (wordMap S v.val).shift
  have tails : |x-y| ≤ S.hi-S.lo := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have ht := mul_le_mul_of_nonneg_left tails (abs_nonneg a)
  have triangle := abs_sub (d + a*(x-y)) (a*(x-y))
  rw [add_sub_cancel_right, abs_mul] at triangle
  have thick : |a| ≤ |d+a*(x-y)| := by
    change ((q : ℝ)-1)*|a| ≤ |d| at gap
    nlinarith [mul_le_mul_of_nonneg_right margin (abs_nonneg a)]
  rw [← full_scale S u, full, full, Aff.eval_outer, Aff.eval_outer]
  change |(wordMap S R.thin).scale * a| ≤ _
  simp only [Aff.eval, ← hs]
  change _ ≤ |(wordMap S R.thin).shift + (wordMap S R.thin).scale *
    ((wordMap S u.val).shift+a*x) - ((wordMap S R.thin).shift +
    (wordMap S R.thin).scale*((wordMap S v.val).shift+a*y))|
  rw [show (wordMap S R.thin).shift + (wordMap S R.thin).scale*((wordMap S u.val).shift+a*x) -
    ((wordMap S R.thin).shift+(wordMap S R.thin).scale*((wordMap S v.val).shift+a*y)) =
    (wordMap S R.thin).scale*(d+a*(x-y)) by dsimp [d]; ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left thick (abs_nonneg _)

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.scale_eq_of_type
#print axioms BanajiYu.Signed.rank_unique
#print axioms BanajiYu.Signed.retained_translation_gap
#print axioms BanajiYu.Signed.full_scale
#print axioms BanajiYu.Signed.first_difference
