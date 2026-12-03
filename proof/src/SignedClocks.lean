import SignedWords
import GroupedPrefixes

/-! A lattice clock counts a block at its completion. A point in the unfinished
initial block has a nonzero age. Every comparison uses one fixed terminal point. -/

namespace BanajiYu.Signed
open Finset Set Prefix

noncomputable section

/-- Durations in a commensurable group, in units of g. They can depend on the rule. -/
structure Lattice {ι : Type*} (S : System ι) (n : ℕ) (g : ℝ) where
  ticks : Rule ι n → ℕ
  pos : ∀ R, 0 < ticks R
  magnitude : ∀ R, |slope S R| = Real.exp (-(ticks R : ℝ)*g)

structure Path {ι : Type*} {S : System ι} {n : ℕ} {g : ℝ} (L : Lattice S n g) where
  rule : ℕ → Rule ι n
  age : ℕ
  inside : age < L.ticks (rule 0)
  reflected : Bool

variable {ι : Type*} {S : System ι} {n : ℕ} {g : ℝ} {L : Lattice S n g} (P : Path L)

def sign : ℝ := if P.reflected then -1 else 1

theorem sign_abs : |sign P| = 1 := by unfold sign; split <;> norm_num

def elapsed (r : ℕ) : ℕ := ∑ j ∈ range r, L.ticks (P.rule j)
def duration (r : ℕ) : ℝ := (L.ticks (P.rule r) : ℝ)*g
def ageTime : ℝ := (P.age : ℝ)*g

@[simp] theorem elapsed_zero : elapsed P 0 = 0 := by simp [elapsed]
theorem elapsed_succ (r : ℕ) : elapsed P (r+1) = elapsed P r + L.ticks (P.rule r) :=
  sum_range_succ _ _
theorem elapsed_strict : StrictMono (elapsed P) :=
  strictMono_nat_of_lt_succ fun r => by rw [elapsed_succ]; exact Nat.lt_add_of_pos_right (L.pos _)

theorem time_eq (r : ℕ) : Prefix.cumulative (duration P) r = (elapsed P r : ℝ)*g := by
  simp [Prefix.cumulative, elapsed, duration, sum_mul]

private theorem cutExists (h : ℕ) : ∃ r, h < elapsed P (r+1) := by
  exact ⟨h, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((elapsed_strict P).id_le (h+1))⟩

def cut (stride m : ℕ) := Nat.find (cutExists P (m*stride+P.age))

theorem cut_spec (stride m : ℕ) :
    elapsed P (cut P stride m) ≤ m*stride+P.age ∧
    m*stride+P.age < elapsed P (cut P stride m + 1) := by
  constructor
  · cases h : cut P stride m with
    | zero => simp
    | succ r =>
      exact le_of_not_gt (Nat.find_min (cutExists P (m*stride+P.age))
        (show r < cut P stride m by omega))
  · exact Nat.find_spec (cutExists P _)

theorem cut_zero (p : ℕ) : cut P p 0 = 0 := by
  apply Nat.le_zero.mp
  apply Nat.find_min'
  simpa [elapsed] using P.inside

theorem cut_mono (p : ℕ) : Monotone (cut P p) := by
  intro a b hab
  apply Nat.find_min'
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right p hab) _).trans_lt (cut_spec P p b).2

/-- There is at most one completion per tick, even with age left over from the past. -/
theorem cut_le (p m : ℕ) : cut P p m ≤ m*p := by
  apply Nat.find_min'
  have h : ∀ r, r + P.age < elapsed P (r+1) := by
    intro r
    induction r with
    | zero => simpa [elapsed] using P.inside
    | succ r ih =>
      rw [elapsed_succ P (r+1)]
      have := L.pos (P.rule (r+1))
      omega
  exact h _

theorem real_cut_spec (hg : 0 < g) (p m : ℕ) :
    Prefix.cumulative (duration P) (cut P p m) ≤ (m:ℝ)*((p:ℝ)*g) + ageTime P ∧
    (m:ℝ)*((p:ℝ)*g)+ageTime P < Prefix.cumulative (duration P) (cut P p m+1) := by
  obtain ⟨h1,h2⟩ := cut_spec P p m
  simp only [time_eq, ageTime]
  have h1' : (elapsed P (cut P p m) : ℝ) ≤ (m:ℝ)*p + P.age := by exact_mod_cast h1
  have h2' : (m:ℝ)*p + P.age < (elapsed P (cut P p m+1) : ℝ) := by exact_mod_cast h2
  constructor
  · simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right h1' hg.le
  · simpa only [add_mul, mul_assoc] using mul_lt_mul_of_pos_right h2' hg

def weight (r : ℕ) : ℝ := ∏ j ∈ range r, slope S (P.rule j)

@[simp] theorem weight_zero : weight P 0 = 1 := by simp [weight]
theorem weight_succ (r : ℕ) : weight P (r+1) = weight P r * slope S (P.rule r) :=
  prod_range_succ _ _

theorem weight_abs (r : ℕ) :
    |weight P r| = Real.exp (-Prefix.cumulative (duration P) r) := by
  induction r with
  | zero => simp [Prefix.cumulative]
  | succ r ih =>
    rw [weight_succ, abs_mul, ih, L.magnitude, ← Real.exp_add]
    congr 1
    simp only [Prefix.cumulative, sum_range_succ, duration]
    ring

theorem weight_anti : Antitone (fun r => |weight P r|) :=
  antitone_nat_of_succ_le fun r => by
    rw [weight_succ, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (slope_le_one S _)

/-- Apply a finite physical address to the same terminal point. -/
def endpoint (f : ℕ → Aff) (start : ℕ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k+1, x => (f start).eval (endpoint f (start+1) k x)

variable [Fintype ι] {q : ℕ}

abbrev History := (j : ℕ) → Choice S q (P.rule j)

def chosen (u : History (q := q) P) (j : ℕ) : Aff := full S (P.rule j) (u j).val

def thickOffset (R : Rule ι n) (w : Word ι n) : ℝ :=
  (wordMap S R.thin).scale * (wordMap S w).shift

def translation (j : ℕ) (w : Choice S q (P.rule j)) : ℝ :=
  sign P * (weight P j / |weight P j|) * thickOffset (S := S) (P.rule j) w.val

theorem signed_amplitude (j : ℕ) (w : Choice S q (P.rule j)) :
    Real.exp (ageTime P-Prefix.cumulative (duration P) j)*translation P j w =
    sign P * Real.exp (ageTime P) * (weight P j * thickOffset (S := S) (P.rule j) w.val) := by
  have hn : |weight P j| ≠ 0 := (weight_abs P j).trans_ne (Real.exp_pos _).ne'
  rw [sub_eq_add_neg, Real.exp_add, ← weight_abs, translation]
  field_simp

theorem endpoint_mem (u : History (q := q) P) (r k : ℕ) {x : ℝ} (hx : x ∈ Icc S.lo S.hi) :
    endpoint (chosen P u) r k x ∈ Icc S.lo S.hi := by
  induction k generalizing r with
  | zero => exact hx
  | succ k ih => exact full_mem S _ _ (ih (r+1))

theorem endpoints_separated (margin : S.hi-S.lo+2 ≤ (q : ℝ))
    (u v : History (q := q) P) (r k : ℕ) {x : ℝ} (hx : x ∈ Icc S.lo S.hi)
    (different : ∃ j < k, u (r+j) ≠ v (r+j)) :
    |weight P (r+k)| ≤ |weight P r| *
      |endpoint (chosen P u) r k x - endpoint (chosen P v) r k x| := by
  induction k generalizing r with
  | zero => simp at different
  | succ k ih =>
    by_cases h : u r = v r
    · have rest : ∃ j < k, u (r+1+j) ≠ v (r+1+j) := by
        obtain ⟨j,hj,ne⟩ := different
        cases j with
        | zero => simp [h] at ne
        | succ j => exact ⟨j, by omega, by rwa [show r+1+j = r+j.succ by omega]⟩
      have inner := ih (r+1) rest
      have hs : (chosen P v r).scale = slope S (P.rule r) := full_scale S _
      have eq : chosen P u r = chosen P v r := by unfold chosen; rw [h]
      simp only [endpoint, eq, Aff.eval, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hs]
      rw [show r+(k+1) = r+1+k by omega]
      simpa only [weight_succ P r, abs_mul, mul_assoc] using inner
    · have one := first_difference S margin h (endpoint_mem P u (r+1) k hx) (endpoint_mem P v (r+1) k hx)
      have le := weight_anti P (show r+1 ≤ r+(k+1) by omega)
      change |weight P (r+(k+1))| ≤ |weight P (r+1)| at le
      rw [weight_succ P r, abs_mul] at le
      exact le.trans (mul_le_mul_of_nonneg_left one (abs_nonneg _))

/-- The physical difference cancels common thin translations and the common terminal tail. -/
theorem difference_sum (u v : History (q := q) P) (r k : ℕ) (x : ℝ) :
    weight P r * (endpoint (chosen P u) r k x - endpoint (chosen P v) r k x) =
    ∑ j ∈ range k, weight P (r+j) * (thickOffset (S := S) (P.rule (r+j)) (u (r+j)).val -
      thickOffset (S := S) (P.rule (r+j)) (v (r+j)).val) := by
  induction k generalizing r with
  | zero => simp [endpoint]
  | succ k ih =>
    have hu := full_scale S (u r)
    have hv := full_scale S (v r)
    rw [sum_range_succ']
    simp only [Nat.add_zero, endpoint, Aff.eval, chosen, hu, hv]
    let term := fun t => weight P t * (thickOffset (S := S) (P.rule t) (u t).val -
      thickOffset (S := S) (P.rule t) (v t).val)
    have reindex : (∑ j ∈ range k, term (r+(j+1))) = ∑ j ∈ range k, term (r+1+j) :=
      sum_congr rfl fun j _ => congrArg term (by omega)
    rw [reindex, ← ih (r+1), weight_succ]
    simp only [full, Aff.outer, Aff.eval, thickOffset]
    ring

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.cut_spec
#print axioms BanajiYu.Signed.cut_le
#print axioms BanajiYu.Signed.real_cut_spec
#print axioms BanajiYu.Signed.signed_amplitude
#print axioms BanajiYu.Signed.endpoints_separated
#print axioms BanajiYu.Signed.difference_sum

