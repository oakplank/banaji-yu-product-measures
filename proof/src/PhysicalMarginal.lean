import FourierSmallBall

/-! A positive Fourier correlation exponent controls even the unconditional
reciprocal marginals. A square of a ball mass counts two independent points. -/

namespace BanajiYu.Signed
open Set Finset MeasureTheory
open scoped ENNReal NNReal BigOperators

noncomputable section

def radius (S : Similarities) : ℝ :=
  1 + ∑ i, (|S.offset i|+1)/(1-|S.slope i|)

theorem radius_pos (S : Similarities) : 0 < radius S := by
  have h := sum_nonneg (s := (univ : Finset (Fin S.count)))
    (fun i _ => div_nonneg (by positivity : 0 ≤ |S.offset i|+1) (sub_pos.mpr (S.contracting i).2).le)
  unfold radius
  linarith

theorem map_into (S : Similarities) (i : Fin S.count) (j : ℕ) {x : ℝ}
    (hx : |x| ≤ radius S + j + 1) : |S.act i x| ≤ radius S + j := by
  have denom := sub_pos.mpr (S.contracting i).2
  have h : (|S.offset i|+1)/(1-|S.slope i|) ≤ radius S := by
    have h' := single_le_sum (s := (univ : Finset (Fin S.count)))
      (f := fun k => (|S.offset k|+1)/(1-|S.slope k|))
      (fun k _ => div_nonneg (by positivity) (sub_pos.mpr (S.contracting k).2).le) (mem_univ i)
    unfold radius
    linarith
  have bound := (div_le_iff₀ denom).mp h
  have h₁ := mul_le_mul_of_nonneg_left hx (abs_nonneg (S.slope i))
  have h₂ := mul_le_mul_of_nonneg_right (S.contracting i).2.le (Nat.cast_nonneg (α := ℝ) j)
  calc
    |S.act i x| ≤ |S.slope i| * |x| + |S.offset i| := by
      simpa [Similarities.act,abs_mul] using abs_add_le (S.slope i*x) (S.offset i)
    _ ≤ _ := by nlinarith [(S.contracting i).2]

theorem bounded_of_selfSimilarLaw (μ : Measure ℝ) (hm : SelfSimilarLaw μ) :
    ∃ M > (0:ℝ), ∀ᵐ x ∂μ, |x| ≤ M := by
  obtain ⟨hprob,S,w,_,hsum,hstat⟩ := hm
  let _ := hprob
  let U := fun j : ℕ => {x : ℝ | |x| ≤ radius S + j}
  have meas (j) : MeasurableSet (U j) := measurableSet_le (by fun_prop) measurable_const
  have mono : Monotone U := fun j l hj x hx => hx.trans (by
    change radius S + (j:ℝ) ≤ radius S + (l:ℝ)
    gcongr)
  have weight : (∑ i, (w i : ℝ≥0∞)) = 1 := by exact_mod_cast hsum
  have step (j : ℕ) : μ (U (j+1)) ≤ μ (U j) := by
    calc
      _ = (∑ i, (w i : ℝ≥0∞))*μ (U (j+1)) := by rw [weight, one_mul]
      _ ≤ ∑ i, (w i : ℝ≥0∞)*(μ.map (S.act i)) (U j) := by
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        apply mul_le_mul_right
        rw [Measure.map_apply (by unfold Similarities.act; fun_prop) (meas j)]
        apply measure_mono
        intro x hx
        apply map_into S i j
        simpa [U, add_assoc] using hx
      _ = μ (U j) := by
        conv_rhs => rw [hstat]
        simp [Measure.finsetSum_apply]
  have eq (j : ℕ) : μ (U j) = μ (U 0) := by
    induction j with
    | zero => rfl
    | succ j ih => exact le_antisymm ((step j).trans_eq ih) (measure_mono (mono j.succ.zero_le))
  have cover : ⋃ j, U j = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j,hj⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨j, by change |x| ≤ radius S + j; linarith [radius_pos S]⟩
  have hone : μ (U 0) = 1 := by
    calc
      _ = ⨆ j, μ (U j) := by simp [eq]
      _ = μ (⋃ j, U j) := mono.measure_iUnion.symm
      _ = 1 := by rw [cover,measure_univ]
  refine ⟨radius S,radius_pos S,?_⟩
  change {x : ℝ | |x| ≤ radius S} ∈ ae μ
  simpa only [U,Nat.cast_zero,add_zero] using (mem_ae_iff_prob_eq_one (meas 0)).2 hone

theorem ball_square_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (y r : ℝ) :
    (μ.real (Metric.ball y r))^2 ≤ (differenceLaw μ).real (Metric.ball 0 (2*r)) := by
  rw [sq, ← measureReal_prod_prod]
  unfold differenceLaw Measure.real
  rw [Measure.map_apply (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1-z.2)) measurableSet_ball]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro z hz
  change z.1-z.2 ∈ Metric.ball 0 (2*r)
  rw [Metric.mem_ball, Real.dist_eq,sub_zero, ← Real.dist_eq]
  linarith [dist_triangle_right z.1 z.2 y, Metric.mem_ball.mp hz.1, Metric.mem_ball.mp hz.2]

theorem uniform_ball_power (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ}
    (hs : 0 < s) (hκ : 2*s < lowerCorrelationDimension μ) :
    ∃ K > (0:ℝ), ∀ y r, 0 < r → μ.real (Metric.ball y r) ≤ K*r^s := by
  obtain ⟨B,hB,r₀,hr₀,small⟩ := close_pair_growth_of_lt_correlationDimension μ (by positivity) hκ
  let K := max (Real.sqrt B * 2^s) ((r₀/2)^s)⁻¹
  have hroot := Real.sq_sqrt hB.le
  refine ⟨K,(by positivity : 0 < Real.sqrt B * (2:ℝ)^s).trans_le (le_max_left _ _),?_⟩
  intro y r hr
  by_cases h : 2*r ≤ r₀
  · have b := (ball_square_le μ y r).trans (small (2*r) (by positivity) h)
    have e : (2*r)^(2*s) = ((2:ℝ)^s * r^s)^2 := by
      rw [mul_comm (2:ℝ) s, Real.rpow_mul (by positivity : 0 ≤ 2*r), Real.rpow_two,
        Real.mul_rpow (by norm_num) hr.le]
    rw [e] at b
    have one : μ.real (Metric.ball y r) ≤ (Real.sqrt B * 2^s)*r^s := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [mul_pow,mul_pow,hroot]
      simpa [mul_pow,mul_assoc] using b
    exact one.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
  · have hle : (r₀/2)^s ≤ r^s := Real.rpow_le_rpow (by positivity) (by linarith) hs.le
    have hd : 0 < (r₀/2)^s := Real.rpow_pos_of_pos (by positivity) _
    calc
      μ.real (Metric.ball y r) ≤ 1 := measureReal_le_one
      _ ≤ ((r₀/2)^s)⁻¹*r^s := by rwa [← div_eq_inv_mul, one_le_div hd]
      _ ≤ K*r^s := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)

theorem reciprocal_power (μ : Measure ℝ) (hm : SelfSimilarLaw μ)
    (hpos : μ.support ⊆ Ioi 0) {s : ℝ} (hs : 0 < s) (hκ : 2*s < lowerCorrelationDimension μ) :
    ∃ K : ℝ≥0, ∀ y r, 0 < r → (μ.map (fun x : ℝ => x⁻¹)) (Metric.ball y r)
      ≤ ENNReal.ofReal ((K:ℝ)*r^s) := by
  let _ := hm.1
  obtain ⟨M,hM,hmass⟩ := bounded_of_selfSimilarLaw μ hm
  obtain ⟨B,hB,hball⟩ := uniform_ball_power μ hs hκ
  let K := B*(2*M^2)^s
  refine ⟨⟨K,by dsimp [K]; positivity⟩,?_⟩
  intro y r hr
  let E := (fun x : ℝ => x⁻¹) ⁻¹' Metric.ball y r ∩ {x | |x| ≤ M ∧ x ≠ 0}
  have full : ∀ᵐ x ∂μ, x ∈ {z : ℝ | |z| ≤ M ∧ z ≠ 0} := by
    filter_upwards [hmass, μ.support_mem_ae] with x hx hy
    exact ⟨hx,(hpos hy).ne'⟩
  rw [Measure.map_apply measurable_inv measurableSet_ball, ← measure_inter_conull full]
  change μ E ≤ ENNReal.ofReal (K*r^s)
  rcases E.eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he]
  have sub : E ⊆ Metric.ball z ((2*M^2)*r) := by
    intro x hx
    change dist x z < _
    have hx' := Metric.mem_ball.mp hx.1
    have hz' := Metric.mem_ball.mp hz.1
    change dist x⁻¹ y < r at hx'
    change dist z⁻¹ y < r at hz'
    have hd : |x⁻¹-z⁻¹| < 2*r := by
      rw [← Real.dist_eq]
      linarith [dist_triangle_right x⁻¹ z⁻¹ y]
    have hmul : |x*z| ≤ M^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul hx.2.1 hz.2.1 (abs_nonneg _) hM.le
    have ident : x-z = -(x*z)*(x⁻¹-z⁻¹) := by field_simp [hx.2.2,hz.2.2]; ring
    rw [Real.dist_eq,ident,abs_mul,abs_neg]
    calc
      _ ≤ M^2*|x⁻¹-z⁻¹| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      _ < M^2*(2*r) := mul_lt_mul_of_pos_left hd (sq_pos_of_pos hM)
      _ = _ := by ring
  have hb := (measureReal_mono sub (μ := μ)).trans (hball z _ (by positivity))
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*M^2) hr.le, ← mul_assoc] at hb
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hb

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.bounded_of_selfSimilarLaw
#print axioms BanajiYu.Signed.ball_square_le
#print axioms BanajiYu.Signed.uniform_ball_power
#print axioms BanajiYu.Signed.reciprocal_power

