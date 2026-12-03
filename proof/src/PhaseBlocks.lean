import PhaseKernel
import StationaryBlock

/-! Continuous phases may move all translations. With finitely many rule
shapes and fixed letter weights for each shape, every block has measurable
bin entropy and a finite uniform information bound, including zero weights. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

structure BlockRegular {D : Ω → Type*} [∀ w,Fintype (D w)] [∀ w,MeasurableSpace (D w)]
    [∀ w,MeasurableSingletonClass (D w)] (T : Ω → Ω) (d : (w : Ω) → D w → ℝ) (p : (w : Ω) → PMF (D w)) (b : ℝ) : Prop where
  kernel : MeasurableLaw (law T d p b)
  entropy : ∀ N : ℕ,Measurable (blockH T d p N b)
  infoBound : ∀ N : ℕ,∃ I : ℝ,∀ w a,info (b^N) (blockD T d N b w) (blockP T p N w) a ≤ I

theorem block_integrable {D : Ω → Type*} [∀ w,Fintype (D w)] [∀ w,MeasurableSpace (D w)]
    [∀ w,MeasurableSingletonClass (D w)] {T : Ω → Ω} {d : (w : Ω) → D w → ℝ} {p : (w : Ω) → PMF (D w)}
    {b : ℝ} (reg : BlockRegular T d p b) (N : ℕ) (P : Measure Ω) [IsFiniteMeasure P] : Integrable (blockH T d p N b) P := by
  obtain ⟨I,hI⟩ := reg.infoBound N
  apply integrable_of_range (C := I) (reg.entropy N)
  intro w
  let q := blockP T p N w
  change 0≤binEntropy (b^N) _ q ∧ binEntropy (b^N) _ q ≤ I
  rw [← mean_info]
  refine ⟨integral_nonneg (fun a => info_nonneg ..),?_⟩
  calc
    _ ≤ ∫ _ : Letters D (word T N w),I ∂q.toMeasure := integral_mono Integrable.of_finite (integrable_const _) (hI w)
    _ = I := by simp

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  {A : R → Type*} [∀ v,Fintype (A v)] [∀ v,MeasurableSpace (A v)] [∀ v,MeasurableSingletonClass (A v)]

omit [MeasurableSpace R] [MeasurableSingletonClass R] [∀ v,MeasurableSpace (A v)] [∀ v,MeasurableSingletonClass (A v)] in
theorem finite_info_bound (p : (v : R) → PMF (A v)) :
    ∃ I : ℝ,∀ (v : R) (b : ℝ) (d : A v → ℝ) (a : A v),info b d (p v) a ≤ I := by
  classical
  let F := fun (v : R) (s : Finset (A v)) => |Real.log (∑ x ∈ s,((p v) x).toReal)|
  refine ⟨∑ v,∑ s : Finset (A v),F v s,?_⟩
  intro v b d a
  let S := univ.filter fun x => bin b (d x) = bin b (d a)
  have first : info b d (p v) a ≤ F v S := neg_le_abs _
  have second : F v S ≤ ∑ s : Finset (A v),F v s := single_le_sum (fun i _ => abs_nonneg _) (mem_univ S)
  have up (u : R) : 0 ≤ ∑ s : Finset (A u),F u s := sum_nonneg fun s _ => abs_nonneg _
  exact (first.trans second).trans (single_le_sum (fun u _ => up u) (mem_univ v))

theorem phase_block_regular (T : Ω → Ω) (mt : Measurable T) (r : Ω → R) (mr : Measurable r)
    (p : (v : R) → PMF (A v)) (d : Ω → (v : R) → A v → ℝ) (md : ∀ v a,Measurable fun w => d w v a)
    (b : ℝ) : BlockRegular T (fun w => d w (r w)) (fun w => p (r w)) b := by
  refine ⟨fun E mE => measurable_phase_mass T mt r mr p d md b mE,?_,?_⟩
  · intro N
    let sel := fun (w : Ω) (i : Fin N) => r (T^[i.val] w)
    let g := fun (w : Ω) (v : RuleBlock N R) (z : Letters A v) => ∑ i : Fin N,b^i.val*d (T^[i.val] w) (v i) (z i)
    have ms : Measurable sel := Measurable.of_eval fun i => mr.comp (mt.iterate i.val)
    have mg (v : RuleBlock N R) (z : Letters A v) : Measurable (fun w => g w v z) :=
      univ.measurable_fun_sum fun i _ => measurable_const.mul ((md (v i) (z i)).comp (mt.iterate i.val))
    exact measurable_phase_entropy sel ms (groupP N p) g mg (b^N)
  · intro N
    obtain ⟨I,hI⟩ := finite_info_bound (groupP N p)
    exact ⟨I,fun w a => hI (fun i : Fin N => r (T^[i.val] w)) (b^N) _ a⟩

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.finite_info_bound
#print axioms BanajiYu.Stationary.phase_block_regular
