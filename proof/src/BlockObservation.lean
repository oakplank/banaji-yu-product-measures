import UpperComponents

/-! Recover the entropy of the first digit at its natural mesh from a
coarse observation of the whole scalar sum. A digit can itself be a long block. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory Prefix TailMass
open scoped ENNReal BigOperators
noncomputable section

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem bin_data_processing (p : PMF A) {g h : ℝ} (d e : A → ℝ)
    (he : ∀ a x, bin g (d x) = bin g (d a) → bin h (e x) = bin h (e a)) :
    binEntropy h e p ≤ binEntropy g d p := by
  classical
  rw [← mean_info,← mean_info,p.integral_eq_sum,p.integral_eq_sum]
  apply sum_le_sum
  intro a _
  simp only [smul_eq_mul]
  by_cases hz : (p a).toReal = 0
  · simp [hz]
  have lower : (p a).toReal ≤ binMass g d p (bin g (d a)) := by
    apply single_le_sum (fun _ _ => ENNReal.toReal_nonneg)
    simp
  have inc : binMass g d p (bin g (d a)) ≤ binMass h e p (bin h (e a)) :=
    sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr ⟨mem_univ _,he a x (mem_filter.mp hx).2⟩)
      (fun _ _ _ => ENNReal.toReal_nonneg)
  exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log
    ((lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)).trans_le lower) inc)) ENNReal.toReal_nonneg

private theorem finite_mass (p : PMF A) (h : ℝ) (d : A → ℝ) (i : ℤ) :
    p.toMeasure.real {a | bin h (d a) = i} = binMass h d p i := by
  classical
  let E := {a | bin h (d a) = i}
  have mE : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  have hr (a) : E.indicator (fun a => p a) a ≠ ⊤ := by
    by_cases ha : a ∈ E <;> simp [ha,p.apply_ne_top a]
  change (p.toMeasure E).toReal = _
  rw [p.toMeasure_apply mE,tsum_fintype,ENNReal.toReal_sum (fun a _ => hr a)]
  unfold binMass
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ E
  · rw [Set.indicator_of_mem ha,ite_eq_left (show bin h (d a) = i from ha)]
  · rw [Set.indicator_of_notMem ha,ite_eq_right (show bin h (d a) ≠ i from ha),ENNReal.toReal_zero]

/-- The entropy of a finite observed digit, computed on any probability space
whose digit marginal is the given finite law. -/
private theorem sample_mesh {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : PMF A)
    (a : Ω → A) (ma : Measurable a) (law : μ.map a = p.toMeasure)
    {h rad : ℝ} (hh : 0 < h) (d : A → ℝ) (hd : ∀ x, |d x| ≤ rad) :
    DyadicEntropy.meshEntropy μ h rad (fun w => d (a w)) = binEntropy h d p := by
  classical
  let S := univ.image (fun x => bin h (d x))
  let I := Icc (bin h (-rad)) (bin h rad)
  have hSI : S ⊆ I := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hd x)).1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hd x)).2 hh.le)⟩
  have mass (i : ℤ) : μ.real ((fun w => ⌊d (a w)/h⌋) ⁻¹' {i}) = binMass h d p i := by
    rw [← finite_mass,← law,map_measureReal_apply ma (Set.Finite.measurableSet (Set.toFinite _))]
    rfl
  change (∑ i ∈ I, Real.negMulLog (μ.real ((fun w => ⌊d (a w)/h⌋) ⁻¹' {i}))) = _
  simp_rw [mass]
  symm
  apply sum_subset hSI
  intro i _ hn
  have empty : univ.filter (fun x => bin h (d x) = i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn (mem_image.mpr ⟨x,mem_univ _,(mem_filter.mp hx).2⟩)
  simp [binMass,empty]

variable {D : ℕ → Type*} [∀ j,Fintype (D j)] [∀ j,MeasurableSpace (D j)] [∀ j,MeasurableSingletonClass (D j)]

/-- At any dyadic width at least (radius + 1) times the block contraction,
observing the full infinite output costs at most log 3 more entropy than the
natural mesh entropy of its first block. This holds for every rule path. -/
theorem observed_first_block {b M : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j)) (hd : ∀ j x, |d j x| ≤ M)
    (j : ℕ) (hscale : (M/(1-b)+1)*b ≤ mesh j) :
    dyadicBits (fullScalarLaw b d p) j * Real.log 2 ≤ binEntropy b (d 0) (p 0) + Real.log 3 := by
  let P := digitMeasure p
  let X := fun w : (j : ℕ) → D j => ∑' l : ℕ, b^l*d l (w l)
  let g := fun a : D 0 => (bin b (d 0 a) : ℝ)*b
  let Y := fun w : (j : ℕ) → D j => g (w 0)
  let rad := max (M/(1-b)) (M+b)
  have mx : Measurable X := Measurable.tsum fun l => measurable_const.mul
    ((measurable_of_finite (d l)).comp (measurable_pi_apply l))
  have my : Measurable Y := (measurable_of_finite g).comp (measurable_pi_apply 0)
  have round (a : D 0) : |d 0 a-g a| ≤ b := by
    have lo := (le_div_iff₀ hb).mp (Int.floor_le (d 0 a/b))
    have hi := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one (d 0 a/b))
    change |d 0 a-(⌊d 0 a/b⌋:ℝ)*b| ≤ b
    rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith
  have hg (a : D 0) : |g a| ≤ rad := by
    have tri := abs_sub_le (g a) (d 0 a) 0
    simp only [sub_zero,abs_sub_comm (g a)] at tri
    exact tri.trans ((by linarith [round a,hd 0 a] : |d 0 a-g a|+|d 0 a| ≤ M+b).trans (le_max_right ..))
  have tail (w : (j : ℕ) → D j) := DyadicEntropy.scalar_tail_bounds hb.le hlt hM (fun l => d l (w l)) (fun l => hd ..) 1
  have hX (w) : |X w| ≤ rad := (tail w).1.trans (le_max_left ..)
  have dist (w) : |X w-Y w| ≤ mesh j := by
    have one : |X w-d 0 (w 0)| ≤ (M/(1-b))*b := by
      simpa only [X,sum_range_one,pow_zero,one_mul,pow_one] using (tail w).2.2
    exact (abs_sub_le (X w) (d 0 (w 0)) (Y w)).trans ((add_le_add one (round _)).trans
      (by linarith [hscale] : M/(1-b)*b+b ≤ mesh j))
  have hh : 0 < mesh j := by unfold mesh; positivity
  have stable := DyadicEntropy.meshEntropy_stability P hh mx my (Filter.Eventually.of_forall hX)
    (Filter.Eventually.of_forall (fun w => hg (w 0))) (Filter.Eventually.of_forall dist)
  have obs := dyadicBits_of_sample P mx (Filter.Eventually.of_forall hX) j
  have samp := sample_mesh P (p 0) (fun w => w 0) (measurable_pi_apply _) (Measure.infinitePi_map_eval _ _) hh g hg
  have decr := bin_data_processing (p 0) (d 0) g (g := b) (h := mesh j)
    (fun _ _ hx => by simp only [g,hx])
  change dyadicBits (P.map X) j * Real.log 2 ≤ _
  rw [obs,div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  change DyadicEntropy.meshEntropy P (mesh j) rad X ≤ _
  change DyadicEntropy.meshEntropy P (mesh j) rad Y = _ at samp
  linarith [(abs_le.mp stable).2]

end
end BanajiYu.Components

#print axioms BanajiYu.Components.observed_first_block
