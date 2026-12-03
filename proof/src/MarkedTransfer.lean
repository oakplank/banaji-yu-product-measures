import BernoulliDimension
import RetainedSum

/-! Transfer the Bernoulli scalar bound to an original path by integrating
over auxiliary marks. The mask depends on both the original path and the
marks; no independence between that mask and the original path is required. -/
namespace BanajiYu.Signed.Mask
open Finset MeasureTheory ProbabilityTheory Prefix Components Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*}

theorem measurable_gap (T D : ℝ) (d : (r : R) → A r → ℝ) :
    MeasurableSet {ω : ℕ → R | ExponentialGap T D (fun j => d (ω j))} := by
  let G := fun (k : ℕ) (v : Fin k → R) => ∀ u w : (i : Fin k) → A (v i), u ≠ w →
    Real.exp (-D*k) ≤ |(∑ i : Fin k,Real.exp (-T)^i.val*d (v i) (u i))-
      (∑ i : Fin k,Real.exp (-T)^i.val*d (v i) (w i))|
  let E := fun k : ℕ => {ω : ℕ → R | G k (fun i => ω i.val)}
  have mE (k : ℕ) : MeasurableSet (E k) := by
    let project := fun (ω : ℕ → R) (i : Fin k) => ω i.val
    have mp : Measurable project := Measurable.of_eval (fun i : Fin k => measurable_pi_apply i.val)
    exact mp (Set.to_countable {v : Fin k → R | G k v}).measurableSet
  have equal : {ω : ℕ → R | ExponentialGap T D (fun j => d (ω j))} = ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),E k := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    exact eventually_atTop
  rw [equal]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => mE k

variable [∀ r,Fintype (A r)] [∀ r,MeasurableSpace (A r)] [∀ r,MeasurableSingletonClass (A r)]
variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    {F : Ω → ℕ → Type*} [∀ ω j,Fintype (F ω j)] [∀ ω j,MeasurableSpace (F ω j)] [∀ ω j,MeasurableSingletonClass (F ω j)]

theorem marked_scalar_transfer (P : Measure Ω) (V : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure V]
    (Q : PMF R) (d : (r : R) → A r → ℝ) (p : (r : R) → PMF (A r))
    {T M rad D : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hr : M/(1-Real.exp (-T)) ≤ rad) (hdiam : 1 ≤ 2*rad)
    (hd : ∀ r x, |d r x| ≤ M) (tags : Ω × U → ℕ → R) (mt : Measurable tags)
    (iid : (P.prod V).map tags = digitMeasure (fun _ : ℕ => Q))
    (gap : ∀ᵐ z ∂(P.prod V), ExponentialGap T D (fun j => d (tags z j)))
    {b H : ℝ} (hb : 0 ≤ b) (hlt : b < 1) (digits : (ω : Ω) → (j : ℕ) → F ω j → ℝ)
    (bound : ∀ ω j w, |digits ω j w| ≤ H) (law : (ω : Ω) → (j : ℕ) → PMF (F ω j)) (mask : Ω × U → Set ℕ)
    (retained : ∀ᵐ z ∂(P.prod V), (digitMeasure (law z.1)).map (part b (digits z.1) (mask z)) =
      ruleLaw (Real.exp (-T)) d p (tags z)) :
    ∀ᵐ ω ∂P, LowerBound (fullScalarLaw b (digits ω) (law ω))
      (ENNReal.ofReal (min 1 ((∑ r,(Q r).toReal*nats (p r))/T))) := by
  let β := Real.exp (-T)
  let s := ENNReal.ofReal (min 1 ((∑ r,(Q r).toReal*nats (p r))/T))
  have hgap : ∀ᵐ v ∂(digitMeasure (fun _ : ℕ => Q)), ExponentialGap T D (fun j => d (v j)) := by
    rw [← iid,ae_map_iff mt.aemeasurable (measurable_gap T D d)]
    exact gap
  have bern := bernoulli_lower_hausdorff Q d p hT hM hr hdiam hd hgap
  rw [← iid] at bern
  have good := ae_of_ae_map mt.aemeasurable bern
  have joint : ∀ᵐ z ∂(P.prod V), LowerBound (fullScalarLaw b (digits z.1) (law z.1)) s := by
    filter_upwards [good,retained] with z g h
    let ω := z.1
    let I := mask z
    let μ := digitMeasure (law ω)
    have m (J : Set ℕ) : Measurable (part b (digits ω) J) := by
      classical
      apply Measurable.tsum
      intro j
      by_cases hj : j ∈ J
      · simp only [Set.indicator_of_mem hj]
        exact measurable_const.mul ((measurable_of_finite _).comp (measurable_pi_apply j))
      · simp only [Set.indicator_of_notMem hj]
        exact measurable_const
    let inst (J : Set ℕ) : IsProbabilityMeasure (μ.map (part b (digits ω) J)) :=
      (Measure.isProbabilityMeasure_map_iff (m J).aemeasurable).mpr inferInstance
    rw [sum_disintegration hb hlt (digits ω) (bound ω) (law ω) I]
    apply lowerBound_sum
    rw [h]
    exact g
  exact (Measure.ae_ae_of_ae_prod joint).mono fun _ hv => hv.exists.choose_spec

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.measurable_gap
#print axioms BanajiYu.Signed.Mask.marked_scalar_transfer
