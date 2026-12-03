import ErgodicWindow
import MeanComponents

/-! On a stationary ergodic clock the original independent digit law has
the same deterministic component estimate. Only the lower deviation of the
clock's observed bin entropy enters the exceptional probability. -/
namespace BanajiYu.Stationary
open Finset MeasureTheory ProbabilityTheory Prefix Components TailMass Filter
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)]
  [∀ u,MeasurableSingletonClass (A u)] (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

abbrev orbit (T : Ω → Ω) (w : Ω) (j : ℕ) := T^[j] w
def law (b : ℝ) (w : Ω) := fullScalarLaw b (fun j => d (orbit T w j)) (fun j => p (orbit T w j))

def loss (ν : Measure ℝ) (rad u : ℝ) (j m : ℕ) :=
  let P := table ν (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  ∑ i,row P i*max 0 (u-entropy P i)

theorem loss_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] {rad u : ℝ} (env : ∀ᵐ x ∂ν,|x| ≤ rad) (hu : 0≤u) (j m : ℕ) :
    0 ≤ loss ν rad u j m ∧ loss ν rad u j m ≤ u := by
  let V := table ν (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  have rn (i) : 0≤row V i := sum_nonneg fun _ _ => measureReal_nonneg
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (rn i) (le_max_left ..)),?_⟩
  calc
    _ ≤ ∑ i,row V i*u := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (max_le hu (sub_le_self _ (component_nonneg V (fun _ _ => measureReal_nonneg) i))) (rn i)
    _ = u := by rw [← sum_mul,show ∑ i,row V i = 1 from rows_total ν rad env j m,one_mul]

theorem rare_loss {P : Measure Ω} [IsProbabilityMeasure P] (erg : Ergodic T P)
    {b M I rad δ ε : ℝ} (hb : 0<b) (hlt : b<1) (hM : 0≤M) (hd : ∀ u w,|d u w| ≤ M)
    (hi : ∀ u w,info b (d u) (p u) w ≤ I) (hδ : 0<δ) (hε : 0<ε)
    (me : Measurable fun u => binEntropy b (d u) (p u)) (inte : Integrable (fun u => binEntropy b (d u) (p u)) P) :
    let J := ∫ u,binEntropy b (d u) (p u) ∂P
    ∀ᶠ k : ℕ in atTop,∀ n j m K L : ℕ,∀ c t : ℝ,0<c → 0<t → t≤1 →
      M/(1-b)+1 ≤ K → b^n*(M/(1-b)) ≤ L*mesh j → mesh (j+m) ≤ b^n*b^k →
      P.real {w | (-Real.log t)*(k*(I/2)^2/c^2+(2*(L:ℝ)+1)*
        (Real.exp (c-k*(J-δ))*(2*(K:ℝ)+1)^k)/t) < loss (law T d p b w) rad (-Real.log t) j m} < ε := by
  intro J
  let f := fun u => binEntropy b (d u) (p u)
  filter_upwards [lower_windows erg f me inte hδ hε] with k win
  intro n j m K L c t hc ht ht1 hK hL hf
  apply (measureReal_mono (s₂ := {w | (∑ a ∈ range k,f (T^[a+n] w)) < (k:ℝ)*(J-δ)}) ?_).trans_lt (win n)
  intro w hw
  by_contra bad
  have enough : (k:ℝ)*(J-δ) ≤ ∑ a ∈ range k,f (T^[a+n] w) := le_of_not_gt bad
  have det := stopped_deficit hb hlt hM (fun j => d (orbit T w j)) (fun j => p (orbit T w j)) (fun _ => hd _)
    (fun _ => hi _) hc n k K L hK hL (by unfold mesh; positivity) (by unfold mesh; positivity) hf ht ht1 (cells rad j) (cells rad (j+m))
  apply (not_lt_of_ge (det.trans ?_)) hw
  apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr (Real.log_nonpos ht.le ht1))
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ ht.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub_left enough c)) (by positivity)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.loss_bounds
#print axioms BanajiYu.Stationary.rare_loss
