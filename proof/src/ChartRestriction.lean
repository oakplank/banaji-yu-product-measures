import ChartConcentration
import ChartStability

/-! One restriction of the original thick words works for every nearby
physical projection. Discarded mass falls exponentially with window length. -/
namespace BanajiYu.Chart
open Set Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section
variable {D : ℕ → Type*} [∀ j,Fintype (D j)] [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)]

omit [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)] in
theorem nearby_prefix {b : ℝ} (hb : 0 < b) (d e : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (near : ∀ j a,|e j a-d j a| ≤ b) (k : ℕ) (w : (j : ℕ) → D j) :
    binProduct b e p (fun i : Fin k => w i) ≤ Real.exp (-(∑ j ∈ range k,nearInfo b 3 (d j) (p j) (w j))) := by
  have one (j : ℕ) : binMass b (e j) (p j) (bin b (e j (w j))) ≤ Real.exp (-nearInfo b 3 (d j) (p j) (w j)) := by
    apply (nearby_bin_mass hb (d j) (e j) (p j) (near j) (w j)).trans
    have m := (show 0 ≤ (p j (w j)).toReal from ENNReal.toReal_nonneg).trans (atom_le_near hb.le 3 (d j) (p j) (w j))
    rw [nearInfo,neg_neg]
    rcases eq_or_lt_of_le m with z|pos
    · rw [← z]; positivity
    · exact (Real.exp_log pos).symm.le
  calc
    _ ≤ ∏ i : Fin k,Real.exp (-nearInfo b 3 (d i) (p i) (w i)) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (fun i _ => one i)
    _ = _ := by rw [← Real.exp_sum,Finset.sum_neg_distrib,Fin.sum_univ_eq_sum_range (fun j => nearInfo b 3 (d j) (p j) (w j))]

set_option maxHeartbeats 600000 in
theorem physical_chart_window {b M B δ τ : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M)
    (K : ℕ) (hK : M/(1-b)+1 ≤ K) (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j))
    (hB : 0 < B) (hd : 0 < δ) (bound : ∀ j a,|nearInfo b 3 (d j) (p j) a| ≤ B) (k : ℕ)
    (mean : (τ+δ)*(k:ℝ) ≤ ∑ j ∈ range k,expected p (fun i => nearInfo b 3 (d i) (p i)) j) :
    ∃ G : Set ((j : ℕ) → D j),MeasurableSet G ∧
      (digitMeasure p).real Gᶜ ≤ Real.exp (-(δ^2/(2*B^2))*(k:ℝ)) ∧
      ∀ e : (j : ℕ) → D j → ℝ,(∀ j a,|e j a| ≤ M) → (∀ j a,|e j a-d j a| ≤ b) → ∀ y : ℝ,
        (digitMeasure p).real {w | |(∑' j : ℕ,b^j*e j (w j))-y| ≤ b^k ∧ w ∈ G} ≤
          Real.exp (-τ*k)*(2*(K:ℝ)+1)^k := by
  let f := fun j => nearInfo b 3 (d j) (p j)
  let G := {w : (j : ℕ) → D j | τ*(k:ℝ) ≤ ∑ j ∈ range k,f j (w j)}
  have mG : MeasurableSet G := measurableSet_le measurable_const ((range k).measurable_fun_sum
    (fun j _ => (measurable_of_finite (f j)).comp (measurable_pi_apply j)))
  refine ⟨G,mG,?_,?_⟩
  · let E : Set ((j : ℕ) → D j) := {w | δ*k ≤ ∑ j ∈ range k,(expected p f j-f j (w j))}
    have tail : (digitMeasure p).real E ≤ _ := low_information p f hB hd bound k
    apply (measureReal_mono (μ := digitMeasure p) (s₁ := Gᶜ) (s₂ := E) ?_).trans tail
    intro w hw
    change ¬ τ*(k:ℝ) ≤ ∑ j ∈ range k,f j (w j) at hw
    change δ*k ≤ ∑ j ∈ range k,(expected p f j-f j (w j))
    rw [sum_sub_distrib]
    change (τ+δ)*k ≤ ∑ j ∈ range k,expected p f j at mean
    linarith [lt_of_not_ge hw]
  · intro e eBound near y
    apply (measureReal_mono ?_).trans (restricted_series hb hlt hM K hK e p eBound k y (Real.exp (-τ*k)) (Real.exp_pos _).le)
    rintro w ⟨win,good⟩
    refine ⟨win,(nearby_prefix hb d e p near k w).trans (Real.exp_le_exp.mpr ?_)⟩
    change τ*k ≤ ∑ j ∈ range k,nearInfo b 3 (d j) (p j) (w j) at good
    linarith

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.nearby_prefix
#print axioms BanajiYu.Chart.physical_chart_window
