import Mathlib.Tactic

/-! Exact label extraction from a finite Markov chain at fixed macroblock
boundaries. Q(s,y,t) records a payload y and a final state t, given state s.
A common minorant of the payload marginals gives independent retained labels. -/
namespace BanajiYu.Signed.Markov
open Finset
noncomputable section

variable {S Y : Type*} [Fintype S] [Fintype Y]
variable (Q : S → Y → S → ℝ) (π : Y → ℝ) (a : ℝ)

def mass (s : S) (y : Y) := ∑ t,Q s y t
def accept (s : S) (y : Y) := a*π y / mass Q s y
def kept (s : S) (y : Y) (t : S) := Q s y t * accept Q π a s y
def erased (s : S) (y : Y) (t : S) := Q s y t * (1-accept Q π a s y)

omit [Fintype Y] in
theorem restores_every_transition (s : S) (y : Y) (t : S) :
    kept Q π a s y t + erased Q π a s y t = Q s y t := by unfold kept erased; ring

omit [Fintype Y] in
theorem splitting_nonnegative (hQ : ∀ s y t, 0 ≤ Q s y t) (ha : 0 < a) (hπ : ∀ y, 0 < π y)
    (minor : ∀ s y, a*π y ≤ mass Q s y) (s : S) (y : Y) (t : S) :
    0 ≤ kept Q π a s y t ∧ 0 ≤ erased Q π a s y t := by
  have hp := mul_pos ha (hπ y)
  have hm := hp.trans_le (minor s y)
  have ok : accept Q π a s y ≤ 1 := (div_le_one hm).mpr (minor s y)
  exact ⟨mul_nonneg (hQ s y t) (div_nonneg hp.le hm.le),mul_nonneg (hQ s y t) (sub_nonneg.mpr ok)⟩

def kernel (z : Option Y) (s t : S) : ℝ :=
  match z with
  | none => ∑ y, erased Q π a s y t
  | some y => kept Q π a s y t

def iidWeight : Option Y → ℝ
  | none => 1-a
  | some y => a*π y

theorem constant_label_rows (rows : ∀ s, (∑ y,mass Q s y) = 1) (sumπ : ∑ y,π y = 1)
    (ha : 0 < a) (hπ : ∀ y, 0 < π y) (minor : ∀ s y, a*π y ≤ mass Q s y)
    (z : Option Y) (s : S) : ∑ t,kernel Q π a z s t = iidWeight π a z := by
  have one (y : Y) : ∑ t,kept Q π a s y t = a*π y := by
    simp only [kept,← sum_mul,accept]
    change mass Q s y * (a*π y / mass Q s y) = _
    have pos := (mul_pos ha (hπ y)).trans_le (minor s y)
    field_simp
  cases z with
  | some y => exact one y
  | none =>
    change (∑ t, ∑ y,erased Q π a s y t) = 1-a
    rw [sum_comm]
    have residual (y : Y) : (∑ t,erased Q π a s y t) = mass Q s y-a*π y := by
      rw [← one y,mass,← Finset.sum_sub_distrib]
      exact sum_congr rfl fun t _ => by linarith [restores_every_transition Q π a s y t]
    simp only [residual,sum_sub_distrib,← mul_sum,rows,sumπ,mul_one]

/-- Sum over all intermediate boundary states on a finite label cylinder. -/
def cylinder (K : Option Y → S → S → ℝ) : List (Option Y) → S → ℝ
  | [], _ => 1
  | z::rest, s => ∑ t,K z s t * cylinder K rest t

theorem iid_cylinders (rows : ∀ s, (∑ y,mass Q s y) = 1) (sumπ : ∑ y,π y = 1)
    (ha : 0 < a) (hπ : ∀ y, 0 < π y) (minor : ∀ s y, a*π y ≤ mass Q s y)
    (zs : List (Option Y)) (s : S) :
    cylinder (kernel Q π a) zs s = (zs.map (iidWeight π a)).prod := by
  induction zs generalizing s with
  | nil => rfl
  | cons z rest ih =>
    simp only [cylinder,ih,← sum_mul,List.map_cons,List.prod_cons,
      constant_label_rows Q π a rows sumπ ha hπ minor]

omit [Fintype S] [Fintype Y] in
/-- A fixed buffer mixes the entrance state. Conditional on that entrance the
payload word has its usual Markov path likelihood, including its intermediate states. -/
theorem payload_minorant {E : Type*} (K : S → E → ℝ) (ρ : E → ℝ) (start : Y → E)
    (likelihood : Y → ℝ) (nonneg : ∀ y,0 ≤ likelihood y)
    (buffer : ∀ s t, a*ρ t ≤ K s t) (s : S) (y : Y) :
    a*(ρ (start y)*likelihood y) ≤ K s (start y)*likelihood y := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (buffer _ _) (nonneg y)

omit [Fintype S] in
/-- Erasures carry no digits. Mean retained entropy per macroblock is a times
the unthinned stationary payload reward. -/
theorem mean_reward (reward : Y → ℝ) :
    (∑ z : Option Y, iidWeight π a z * z.elim 0 reward) = a * ∑ y,π y*reward y := by
  rw [Fintype.sum_option,Finset.mul_sum]
  simp [iidWeight,mul_assoc]

/-- Prefix kernels can be iterated to make the common stationary minorant as
close to one as needed. The exponent here counts repetitions of a fixed buffer. -/
def iterate [DecidableEq S] (K : S → S → ℝ) : ℕ → S → S → ℝ
  | 0, s, t => if s = t then 1 else 0
  | m+1, s, t => ∑ u, iterate K m s u * K u t

theorem amplified_minorant [DecidableEq S] (K : S → S → ℝ) (ρ : S → ℝ)
    (rows : ∀ s, ∑ t,K s t = 1) (sumρ : ∑ t,ρ t = 1)
    (stationary : ∀ t, (∑ u,ρ u*K u t) = ρ t)
    (minor : ∀ s t,a*ρ t ≤ K s t) (m : ℕ) (s t : S) :
    (1-(1-a)^m)*ρ t ≤ iterate K m s t := by
  classical
  have row (j : ℕ) (i : S) : (∑ u,iterate K j i u) = 1 := by
    induction j with
    | zero => simp [iterate]
    | succ j ih =>
      simp only [iterate]
      rw [sum_comm]
      simp only [← mul_sum,rows,mul_one,ih]
  induction m generalizing s t with
  | zero => simp [iterate]; split <;> norm_num
  | succ m ih =>
    let b := 1-(1-a)^m
    have part (u) : 0 ≤ iterate K m s u-b*ρ u := sub_nonneg.mpr (ih s u)
    have est := sum_le_sum (s := (univ : Finset S)) (fun u _ =>
      mul_le_mul_of_nonneg_left (minor u t) (part u))
    have fn (u : S) : (iterate K m s u-b*ρ u)*K u t =
        iterate K m s u*K u t-b*(ρ u*K u t) := by ring
    simp only [← sum_mul,sum_sub_distrib,← mul_sum,fn,row,sumρ,mul_one,stationary] at est
    change (1-(1-a)^(m+1))*ρ t ≤ ∑ u,iterate K m s u*K u t
    rw [pow_succ]
    dsimp only [b] at est
    linarith only [est]

end
end BanajiYu.Signed.Markov

#print axioms BanajiYu.Signed.Markov.restores_every_transition
#print axioms BanajiYu.Signed.Markov.splitting_nonnegative
#print axioms BanajiYu.Signed.Markov.iid_cylinders
#print axioms BanajiYu.Signed.Markov.payload_minorant
#print axioms BanajiYu.Signed.Markov.mean_reward
#print axioms BanajiYu.Signed.Markov.amplified_minorant

