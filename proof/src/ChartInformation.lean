import TailInformation

/-! The mass in a small neighborhood of a reference digit controls each
nearby projection's bin mass. Its average information costs only a fixed
number of nats, independently of the number of words or physical scale. -/
namespace BanajiYu.Chart
open Set Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section
variable {A : Type*} [Fintype A]

def nearMass (b : ℝ) (L : ℕ) (d : A → ℝ) (p : PMF A) (a : A) :=
  ∑ z,if |d z-d a| ≤ (L:ℝ)*b then (p z).toReal else 0

def nearInfo (b : ℝ) (L : ℕ) (d : A → ℝ) (p : PMF A) (a : A) := -Real.log (nearMass b L d p a)

theorem total (p : PMF A) : ∑ a,(p a).toReal=1 := by
  have h : ∑ a,p a=1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),h,ENNReal.toReal_one]

theorem near_le_one (b : ℝ) (L : ℕ) (d : A → ℝ) (p : PMF A) (a : A) : nearMass b L d p a ≤ 1 := by
  rw [← total p]
  exact sum_le_sum fun j _ => by split <;> simp

theorem atom_le_near {b : ℝ} (hb : 0 ≤ b) (L : ℕ) (d : A → ℝ) (p : PMF A) (a : A) :
    (p a).toReal ≤ nearMass b L d p a := by
  let f := fun z => if |d z-d a| ≤ (L:ℝ)*b then (p z).toReal else 0
  have ha : f a=(p a).toReal := by simp [f,mul_nonneg (Nat.cast_nonneg L) hb]
  rw [← ha]
  exact single_le_sum (f := f) (fun j _ => by dsimp [f]; split <;> simp) (mem_univ a)

theorem tilted_neighborhood {b : ℝ} (hb : 0 < b) (L : ℕ) (d : A → ℝ) (p : PMF A) :
    (∑ a,tilt b d p a*nearMass b L d p a) ≤ 2*(L:ℝ)+1 := by
  classical
  calc
    _ = ∑ z,(p z).toReal*∑ a,if |d a-d z| ≤ (L:ℝ)*b then tilt b d p a else 0 := by
      simp only [nearMass,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro a _
      rw [abs_sub_comm (d z) (d a)]
      split <;> simp [mul_comm]
    _ ≤ ∑ z,(p z).toReal*(2*(L:ℝ)+1) := sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (single_window hb L d p (d z)) ENNReal.toReal_nonneg
    _ = _ := by rw [← sum_mul,total,one_mul]

theorem near_information_cost {b : ℝ} (hb : 0 < b) (L : ℕ) (d : A → ℝ) (p : PMF A) :
    (∑ a,(p a).toReal*info b d p a) ≤ (∑ a,(p a).toReal*nearInfo b L d p a)+(2*(L:ℝ)+1) := by
  have point (a : A) : (p a).toReal*info b d p a ≤
      (p a).toReal*nearInfo b L d p a+tilt b d p a*nearMass b L d p a := by
    let t := (p a).toReal
    let q := binMass b d p (bin b (d a))
    let m := nearMass b L d p a
    have qt : t ≤ q := single_le_sum (fun _ _ => ENNReal.toReal_nonneg)
      (mem_filter.mpr ⟨mem_univ a,rfl⟩)
    have mt : t ≤ m := atom_le_near hb.le L d p a
    change t*(-Real.log q) ≤ t*(-Real.log m)+(t/q)*m
    rcases eq_or_lt_of_le (show 0 ≤ t from ENNReal.toReal_nonneg) with hz|ht
    · rw [← hz]; simp
    have hq := ht.trans_le qt
    have hm := ht.trans_le mt
    have h : Real.log (m/q) ≤ m/q := by linarith [Real.log_le_sub_one_of_pos (div_pos hm hq)]
    rw [Real.log_div hm.ne' hq.ne'] at h
    have rate := mul_le_mul_of_nonneg_left h ht.le
    simp only [div_eq_mul_inv] at rate ⊢
    nlinarith only [rate]
  have h := sum_le_sum (s := univ) (fun a _ => point a)
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add_right (tilted_neighborhood hb L d p) _)

theorem same_bin_close {b x y : ℝ} (hb : 0 < b) (eqn : bin b x=bin b y) : |x-y| < b := by
  change ⌊x/b⌋=⌊y/b⌋ at eqn
  have lo := Int.floor_le (x/b)
  have hi := Int.lt_floor_add_one (x/b)
  rw [eqn] at lo hi
  have h : |(x-y)/b| < 1 := by
    rw [sub_div,abs_lt]
    constructor <;> linarith [Int.floor_le (y/b),Int.lt_floor_add_one (y/b)]
  rwa [abs_div,abs_of_pos hb,div_lt_iff₀ hb,one_mul] at h

theorem nearby_bin_mass {b : ℝ} (hb : 0 < b) (d e : A → ℝ) (p : PMF A)
    (near : ∀ a,|e a-d a| ≤ b) (a : A) : binMass b e p (bin b (e a)) ≤ nearMass b 3 d p a := by
  classical
  rw [binMass,sum_filter]
  apply sum_le_sum
  intro z _
  by_cases h : bin b (e z)=bin b (e a)
  · have mid := same_bin_close hb h
    have l := abs_sub_le (d z) (e z) (e a)
    have r := abs_sub_le (d z) (e a) (d a)
    rw [abs_sub_comm (d z) (e z)] at l
    have bound : |d z-d a| ≤ (3:ℕ)*b := by push_cast; linarith [near z,near a]
    simp only [h,ite_true,bound,le_refl]
  · simp only [h,ite_false]
    split <;> simp

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.near_information_cost
#print axioms BanajiYu.Chart.nearby_bin_mass
