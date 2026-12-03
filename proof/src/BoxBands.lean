import BoxMultiplier

/-! A box average has no compact Fourier support. Sum the true tails
on dyadic annuli, using the thick energy bound at their individual scales. -/

open MeasureTheory Set
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def frequencyAnnulus (a b : ℝ) := {x : ℝ | a ≤ |x| ∧ |x| < b}

private theorem measurable_annulus (a b : ℝ) : MeasurableSet (frequencyAnnulus a b) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

private theorem squared_on (E : Measure ℝ) (f : ℝ → ℝ) {S : Set ℝ} (sm : MeasurableSet S)
    {C W : ℝ} (size : E S ≤ ENNReal.ofReal W) (bd : ∀ x ∈ S, |f x| ≤ C) :
    (∫⁻ x in S, ENNReal.ofReal ((f x)^2) ∂E) ≤ ENNReal.ofReal (C^2*W) := by
  have each (x) (hx : x ∈ S) : (f x)^2 ≤ C^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (bd x hx) 2
  calc
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (C^2) ∂E := setLIntegral_mono' sm (fun x hx => ENNReal.ofReal_le_ofReal (each x hx))
    _ = _ := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (C^2)*ENNReal.ofReal W := mul_le_mul_right size _
    _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm

theorem box_high_frequency (E : Measure ℝ) {U V W : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hW : 0 ≤ W) (mass : ∀ n : ℕ, E (Metric.ball 0 ((2:ℝ)^(n+1)*V)) ≤ ENNReal.ofReal ((2:ℝ)^(n+1)*W)) :
    (∫⁻ x in {x : ℝ | V ≤ |x|}, ENNReal.ofReal ((boxMultiplier (x/U))^2) ∂E) ≤
      ENNReal.ofReal (36*(U/V)^2*W) := by
  let F (x : ℝ) := ENNReal.ofReal ((boxMultiplier (x/U))^2)
  let A (n : ℕ) := frequencyAnnulus ((2:ℝ)^n*V) ((2:ℝ)^(n+1)*V)
  let D := 36*(U/V)^2*W
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  have cover : {x : ℝ | V ≤ |x|} ⊆ ⋃ n : ℕ,A n := by
    intro x hx
    obtain ⟨n,l,u⟩ := exists_nat_pow_near ((one_le_div hV).mpr hx) (by norm_num : (1:ℝ) < 2)
    exact mem_iUnion.mpr ⟨n,(le_div_iff₀ hV).mp l,(div_lt_iff₀ hV).mp u⟩
  have part (n : ℕ) : (∫⁻ x in A n,F x ∂E) ≤ ENNReal.ofReal (D/2/2^n) := by
    have vp : 0 < (2:ℝ)^n*V := by positivity
    have inside : A n ⊆ Metric.ball 0 ((2:ℝ)^(n+1)*V) := by
      intro x hx; apply Metric.mem_ball.mpr
      simpa only [Real.dist_eq,sub_zero] using hx.2
    have size : E (A n) ≤ ENNReal.ofReal ((2:ℝ)^(n+1)*W) := (measure_mono inside).trans (mass n)
    have bd (x : ℝ) (hx : x ∈ A n) : |boxMultiplier (x/U)| ≤ 3*U/((2:ℝ)^n*V) := by
      have x0 : 0 < |x| := vp.trans_le hx.1
      have lim := (boxMultiplier_bounds (x/U)).2.2 (div_ne_zero (abs_pos.mp x0) hU.ne')
      rw [abs_div,abs_of_pos hU] at lim
      calc
        _ ≤ _ := lim
        _ = 3*U/|x| := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) vp hx.1
    refine (squared_on E (fun x => boxMultiplier (x/U)) (measurable_annulus _ _) size bd).trans_eq ?_
    congr 1; dsimp [D]; rw [pow_succ (2:ℝ) n]; field_simp; ring
  calc
    _ ≤ ∫⁻ x in ⋃ n : ℕ,A n,F x ∂E := lintegral_mono_set cover
    _ ≤ ∑' n : ℕ,∫⁻ x in A n,F x ∂E := lintegral_iUnion_le A F
    _ ≤ ∑' n : ℕ,ENNReal.ofReal (D/2/2^n) := ENNReal.tsum_le_tsum part
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (show ∀ n : ℕ, 0 ≤ D/2/2^n by intro n; positivity)
        (summable_geometric_two' D),tsum_geometric_two' D]

theorem box_three_bands (E : Measure ℝ) {U V T L M W : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hT : 0 < T) (hL : 0 ≤ L) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (low : E (Metric.ball 0 V) ≤ ENNReal.ofReal L) (middle : E (frequencyAnnulus V T) ≤ ENNReal.ofReal M)
    (high : ∀ n : ℕ, E (Metric.ball 0 ((2:ℝ)^(n+1)*T)) ≤ ENNReal.ofReal ((2:ℝ)^(n+1)*W)) :
    (∫⁻ x, ENNReal.ofReal ((boxMultiplier (x/U))^2) ∂E) ≤
      ENNReal.ofReal ((V/U)^4*L+4*M+36*(U/T)^2*W) := by
  let F (x : ℝ) := ENNReal.ofReal ((boxMultiplier (x/U))^2)
  let A := Metric.ball (0:ℝ) V
  let B := frequencyAnnulus V T
  let C := {x : ℝ | T ≤ |x|}
  have cover : A ∪ B ∪ C=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases lt : |x|<V
    · exact Or.inl (Or.inl (Metric.mem_ball.mpr (by simpa only [Real.dist_eq,sub_zero] using lt)))
    by_cases lt' : |x|<T
    · exact Or.inl (Or.inr ⟨le_of_not_gt lt,lt'⟩)
    · exact Or.inr (le_of_not_gt lt')
  have bd (x : ℝ) (hx : x ∈ A) : |boxMultiplier (x/U)| ≤ (V/U)^2 := by
    have h : |x| ≤ V := by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp hx).le
    have abs' : |x/U| ≤ V/U := by rw [abs_div,abs_of_pos hU]; exact div_le_div_of_nonneg_right h hU.le
    exact (boxMultiplier_bounds _).1.trans (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x/U)) abs' 2)
  have lo := squared_on E (fun x => boxMultiplier (x/U)) Metric.isOpen_ball.measurableSet low bd
  have mid := squared_on E (fun x => boxMultiplier (x/U)) (measurable_annulus V T)
    middle (fun x _ => (boxMultiplier_bounds (x/U)).2.1)
  have tail := box_high_frequency E hU hT hW high
  calc
    _ = ∫⁻ x in A ∪ B ∪ C,F x ∂E := by rw [cover,Measure.restrict_univ]
    _ ≤ (∫⁻ x in A ∪ B,F x ∂E)+(∫⁻ x in C,F x ∂E) := lintegral_union_le F _ _
    _ ≤ (∫⁻ x in A,F x ∂E)+(∫⁻ x in B,F x ∂E)+(∫⁻ x in C,F x ∂E) :=
      add_le_add (lintegral_union_le F A B) le_rfl
    _ ≤ _ := (add_le_add (add_le_add lo mid) tail).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring)

#print axioms box_high_frequency
#print axioms box_three_bands

end
end BanajiYu.Continue45
