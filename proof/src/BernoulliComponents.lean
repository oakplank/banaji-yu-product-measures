import SeriesCut

/-! A quantitative ordinary-grid component estimate for Bernoulli rule paths.
The probability on rule sequences and the probability on the conditional
digits are distinct. The bound is uniform in the starting index. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory BanajiYu.Prefix BanajiYu.TailMass
open scoped ENNReal BigOperators
noncomputable section

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Chebyshev's inequality for the rule entropy in an arbitrary fixed window
of an iid sequence. No constant depends on the starting position. -/
theorem iid_window (Q : PMF R) (f : R → ℝ) {A c : ℝ} (bound : ∀ l, |f l| ≤ A)
    (hc : 0 < c) (n k : ℕ) :
    let P := digitMeasure (fun _ : ℕ => Q)
    let J := ∑ l, (Q l).toReal*f l
    P.real {ω | (∑ j ∈ range k, f (ω (j+n))) < k*J-c} ≤ k*A^2/c^2 := by
  let P := digitMeasure (fun _ : ℕ => Q)
  let X := fun j (w : ℕ → R) => f (w (j+n))
  let Y := ∑ j ∈ range k, X j
  let J := ∑ l, (Q l).toReal*f l
  have m (j : ℕ) : Measurable (X j) := (measurable_of_finite f).comp (measurable_pi_apply _)
  have bd (j : ℕ) : ∀ᵐ w ∂P, X j w ∈ Set.Icc (-A) A :=
    Filter.Eventually.of_forall (fun w => abs_le.mp (bound _))
  have lp (j : ℕ) : MemLp (X j) 2 P := memLp_of_bounded (bd j) (m j).aestronglyMeasurable 2
  have il : iIndepFun (fun (j : ℕ) (w : ℕ → R) => f (w j)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => Q.toMeasure) (X := fun _ => f) (fun _ => measurable_of_finite f)
  have hvar : variance Y P ≤ k*A^2 := by
    rw [show Y = ∑ j ∈ range k, X j from rfl,IndepFun.variance_sum (fun j _ => lp j)
      (fun i _ j _ h => il.indepFun (show i+n ≠ j+n from fun he => h (Nat.add_right_cancel he)))]
    calc
      _ ≤ ∑ _j ∈ range k, A^2 := sum_le_sum fun j _ =>
        (variance_le_sq_of_bounded (bd j) (m j).aemeasurable).trans_eq (by ring)
      _ = _ := by simp
  have int (j : ℕ) : ∫ w, X j w ∂P = J := by
    have ev := Measure.infinitePi_map_eval (fun _ : ℕ => Q.toMeasure) (j+n)
    change P.map (fun w => w (j+n)) = _ at ev
    calc
      _ = ∫ x, f x ∂Q.toMeasure := by rw [← ev,integral_map (measurable_pi_apply _).aemeasurable
          (measurable_of_finite f).aestronglyMeasurable]
      _ = _ := Q.integral_eq_sum f
  have hsum : ∫ w, Y w ∂P = k*J := by
    simp only [Y,Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => (lp j).integrable (by norm_num))]
    simp [int]
  have hsub : {w | (∑ j ∈ range k, f (w (j+n))) < k*J-c} ⊆
      {w | c ≤ |Y w - ∫ v, Y v ∂P|} := by
    intro w hw
    change (∑ j ∈ range k, f (w (j+n))) < k*J-c at hw
    have h : Y w < k*J-c := by simpa only [Y,Finset.sum_apply,X] using hw
    change c ≤ |Y w - ∫ v, Y v ∂P|
    rw [hsum]
    exact (show c ≤ -(Y w-k*J) by linarith).trans (neg_le_abs _)
  have hp := (measure_mono (μ := P) hsub).trans
    (meas_ge_le_variance_div_sq (memLp_finsetSum' _ (fun j _ => lp j)) hc)
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))).trans
    (div_le_div_of_nonneg_right hvar (sq_nonneg _))

variable {A : R → Type*} [∀ r, Fintype (A r)] [∀ r, MeasurableSpace (A r)]
  [∀ r, MeasurableSingletonClass (A r)]

set_option maxHeartbeats 600000 in
/-- The mean scalar bin entropy under the actual label distribution controls
component deficits with high selection probability. An erasure has its own
one-point digit law. No lower bound for branching or separation is assumed. -/
theorem bernoulli_deficit (Q : PMF R) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    {b M B V c z H h t : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M)
    (hd : ∀ r a, |d r a| ≤ M) (hi : ∀ r a, info b (d r) (p r) a ≤ B)
    (hv : ∀ r, |binEntropy b (d r) (p r)| ≤ V) (hc : 0 < c) (hz : 0 < z)
    (n k K L : ℕ) (hK : M/(1-b)+1 ≤ K) (hL : b^n*(M/(1-b)) ≤ L*H)
    (hH : 0 < H) (hh : 0 < h) (hf : h ≤ b^n*b^k) (ht : 0 < t) (ht1 : t ≤ 1)
    (I J : Finset ℤ) :
    let hbar := ∑ r, (Q r).toReal * binEntropy b (d r) (p r)
    let bound := (-Real.log t) * (k*(B/2)^2/c^2 + (2*(L:ℝ)+1)*
      (Real.exp (c+z-k*hbar)*(2*(K:ℝ)+1)^k)/t)
    let tab := fun (ω : ℕ → R) => table (fullScalarLaw b (fun j => d (ω j)) (fun j => p (ω j))) H h I J
    (digitMeasure (fun _ : ℕ => Q)).real {ω | bound <
      ∑ i, row (tab ω) i * max 0 (-Real.log t - entropy (tab ω) i)} ≤ k*V^2/z^2 := by
  let f := fun r => binEntropy b (d r) (p r)
  let hbar := ∑ r, (Q r).toReal*f r
  refine (measureReal_mono (μ := digitMeasure (fun _ : ℕ => Q))
    (s₂ := {w : ℕ → R | (∑ j ∈ range k, f (w (j+n))) < k*hbar-z}) ?_).trans (iid_window Q f hv hz n k)
  intro w hw
  change (∑ j ∈ range k, f (w (j+n))) < k*hbar-z
  by_contra hbad
  have hsum := le_of_not_gt hbad
  have part := stopped_deficit hb hlt hM (fun j => d (w j)) (fun j => p (w j)) (fun j => hd (w j))
    (fun j => hi (w j)) hc n k K L hK hL hH hh hf ht ht1 I J
  have ex : Real.exp (c-∑ j ∈ range k, f (w (j+n))) ≤ Real.exp (c+z-k*hbar) :=
    Real.exp_le_exp.mpr (by linarith)
  apply (not_lt_of_ge (part.trans _)) hw
  apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr (Real.log_nonpos ht.le ht1))
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ ht.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right ex (by positivity)

end
end BanajiYu.Components

#print axioms BanajiYu.Components.iid_window
#print axioms BanajiYu.Components.bernoulli_deficit
