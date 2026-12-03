import FineEntropyLimit

/-! Grouped physical prefixes. A coordinate contributes the whole blocks completed
in a stride. Its current block can have a nonzero initial age. Digit translations
can have either sign and can already include the sign of the thin subword. -/

open Filter Finset MeasureTheory
open scoped Topology BigOperators

namespace BanajiYu.Prefix

noncomputable section

def cumulative (f : ℕ → ℝ) (m : ℕ) : ℝ := ∑ j ∈ range m, f j

private theorem cumulative_mono {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : Monotone (cumulative f) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [cumulative, Finset.sum_range_succ, hf]

/-- The number of completed blocks grows without bound even with a nonzero
initial age. Dividing total reward by the number of strides gives T E[H]/E[L]. -/
theorem renewal_reward {duration reward : ℕ → ℝ} (c : ℕ → ℕ) {age T L J cap : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hpos : ∀ j, 0 < duration j)
    (hcap : ∀ j, duration j ≤ cap)
    (cut : ∀ m : ℕ, cumulative duration (c m) ≤ ↑m * T + age ∧
      ↑m * T + age < cumulative duration (c m + 1))
    (timeMean : Tendsto (fun n : ℕ => cumulative duration n / n) atTop (𝓝 L))
    (rewardMean : Tendsto (fun n : ℕ => cumulative reward n / n) atTop (𝓝 J)) :
    Tendsto (fun m : ℕ => cumulative reward (c m) / m) atTop (𝓝 (T * (J / L))) := by
  have htime : Tendsto (fun m : ℕ => (m : ℝ) * T + age) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  have hc : Tendsto c atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [htime.eventually_ge_atTop (cumulative duration n)] with m hm
    by_contra! h
    exact (cut m).2.not_ge ((cumulative_mono (fun j => (hpos j).le) (Nat.succ_le_of_lt h)).trans hm)
  have hscaled : Tendsto (fun m : ℕ => cumulative duration (c m) / m) atTop (𝓝 T) := by
    have offset (v : ℝ) : Tendsto (fun m : ℕ => T + v / m) atTop (𝓝 T) := by
      simpa using (tendsto_const_nhds (x := T)).add (tendsto_const_div_atTop_nhds_zero_nat v)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (offset (age - cap)) (offset age)
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [le_div_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']
      have h := (cut m).2
      simp only [cumulative, sum_range_succ] at h ⊢
      linarith [hcap (c m)]
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']
      linarith [(cut m).1]
  have ratio := (rewardMean.comp hc).div (timeMean.comp hc) hL.ne'
  apply (hscaled.mul ratio).congr'
  filter_upwards [hc.eventually (eventually_gt_atTop 0),
    (timeMean.comp hc).eventually_const_lt hL] with m hcpos hs
  change 0 < cumulative duration (c m) / (c m : ℝ) at hs
  have hn : (c m : ℝ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have ht : cumulative duration (c m) ≠ 0 := by
    intro he
    simp [he] at hs
  change cumulative duration (c m) / m *
    ((cumulative reward (c m) / c m) / (cumulative duration (c m) / c m)) = _
  field_simp

variable {k : ℕ} (A : Fin k → ℕ → Type*) [∀ i r, Fintype (A i r)]
variable (c : Fin k → ℕ → ℕ)

/-- A tuple contains precisely the completed original-coordinate blocks. A
coordinate with no renewal in this stride contributes the empty tuple. -/
abbrev StrideTuple (j : ℕ) :=
  (i : Fin k) → (a : Fin (c i (j + 1) - c i j)) → A i (c i j + a)

variable {A}

def strideLaw (p : (i : Fin k) → (r : ℕ) → PMF (A i r)) (j : ℕ) :
    PMF (StrideTuple A c j) :=
  wordLaw (fun i => wordLaw (fun a : Fin (c i (j + 1) - c i j) => p i (c i j + a)))

/-- Physical scalar translation in stride j. The r-th word starts at time
S_i(r) - age_i. Multiplication by exp(jT) converts its amplitude to stride units. -/
def strideDigit (T : ℝ) (e age : Fin k → ℝ) (duration : Fin k → ℕ → ℝ)
    (tr : (i : Fin k) → (r : ℕ) → A i r → ℝ) (j : ℕ) (w : StrideTuple A c j) : ℝ :=
  ∑ i, ∑ a : Fin (c i (j + 1) - c i j),
    e i * Real.exp (↑j * T + age i - cumulative (duration i) (c i j + a)) *
    tr i (c i j + a) (w i a)

omit [∀ i r, Fintype (A i r)] in
/-- Expanding the scalar coding map cancels the artificial stride normalization. -/
theorem prefixValue_eq_physical (T : ℝ) (e age : Fin k → ℝ) (duration : Fin k → ℕ → ℝ)
    (tr : (i : Fin k) → (r : ℕ) → A i r → ℝ) (m : ℕ)
    (w : (j : Fin m) → StrideTuple A c j) :
    prefixValue (Real.exp (-T)) (strideDigit c T e age duration tr) m w =
      ∑ j : Fin m, ∑ i, ∑ a : Fin (c i (↑j + 1) - c i j),
        e i * Real.exp (age i - cumulative (duration i) (c i j + a)) *
        tr i (c i j + a) (w j i a) := by
  classical
  unfold prefixValue strideDigit
  apply sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  rw [← Real.exp_nat_mul]
  let s := cumulative (duration i) (c i j + a)
  have he : Real.exp (age i - s) =
      Real.exp ((j : ℝ) * -T) * Real.exp ((j : ℝ) * T + age i - s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ac_rfl

theorem stride_entropy_telescope (p : (i : Fin k) → (r : ℕ) → PMF (A i r))
    (hzero : ∀ i, c i 0 = 0) (hmono : ∀ i, Monotone (c i)) (m : ℕ) :
    cumulative (fun j => nats (strideLaw c p j)) m =
      ∑ i, cumulative (fun r => nats (p i r)) (c i m) := by
  classical
  induction m with
  | zero => simp [cumulative, hzero]
  | succ m ih =>
    rw [cumulative, sum_range_succ]
    change cumulative _ m + nats (strideLaw c p m) = _
    rw [ih]
    simp only [strideLaw, nats_wordLaw, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    let f := fun r => nats (p i r)
    have he := Fin.sum_univ_eq_sum_range (fun r => f (c i m + r)) (c i (m + 1) - c i m)
    change cumulative f (c i m) + _ = cumulative f (c i (m + 1))
    rw [he, cumulative, ← sum_range_add, Nat.add_sub_of_le (hmono i (Nat.le_succ m))]
    rfl

/-- The manuscript's fine-entropy limit for a lattice group, on any path
with the specified block means and geometric prefix gap. Inputs are block
statistics, actual renewal cuts and translations. -/
theorem grouped_fine_entropy_limit {diam T D : ℝ} (hd : 1 ≤ diam) (hT : 0 < T)
    (q : ℕ) (hq : D / T < ((q + 1 : ℕ) : ℝ))
    (e age L J : Fin k → ℝ) (duration : Fin k → ℕ → ℝ) (cap : ℝ)
    (p : (i : Fin k) → (r : ℕ) → PMF (A i r))
    (tr : (i : Fin k) → (r : ℕ) → A i r → ℝ)
    (hL : ∀ i, 0 < L i) (hpos : ∀ i j, 0 < duration i j)
    (hcap : ∀ i j, duration i j ≤ cap)
    (hzero : ∀ i, c i 0 = 0) (hmono : ∀ i, Monotone (c i))
    (cut : ∀ i (m : ℕ), cumulative (duration i) (c i m) ≤ ↑m * T + age i ∧
      ↑m * T + age i < cumulative (duration i) (c i m + 1))
    (timeMean : ∀ i, Tendsto (fun n : ℕ => cumulative (duration i) n / n) atTop (𝓝 (L i)))
    (rewardMean : ∀ i, Tendsto (fun n : ℕ => cumulative (fun r => nats (p i r)) n / n)
      atTop (𝓝 (J i)))
    (gap : ExponentialGap T D (strideDigit c T e age duration tr)) :
    Tendsto (fun n : ℕ => fineBits diam T q (strideDigit c T e age duration tr)
      (strideLaw c p) n / n) atTop (𝓝 (∑ i, J i / L i)) := by
  have limits (i : Fin k) := renewal_reward (c i) hT (hL i) (hpos i) (hcap i) (cut i)
    (timeMean i) (rewardMean i)
  have mean : Tendsto (fun m : ℕ => cumulative (fun j => nats (strideLaw c p j)) m / m)
      atTop (𝓝 (∑ i, T * (J i / L i))) := by
    simp_rw [stride_entropy_telescope c p hzero hmono, Finset.sum_div]
    exact tendsto_finsetSum _ (fun i _ => limits i)
  have h := fine_entropy_limit hd hT q hq _ (strideLaw c p) gap mean
  simpa only [← Finset.mul_sum, mul_div_cancel_left₀ _ hT.ne'] using h

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.renewal_reward
#print axioms BanajiYu.Prefix.prefixValue_eq_physical
#print axioms BanajiYu.Prefix.stride_entropy_telescope
#print axioms BanajiYu.Prefix.grouped_fine_entropy_limit
