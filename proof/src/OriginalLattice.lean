import PhysicalRenewal

/-! The same finite IFS and the same original weights define both the physical
coefficient and every subsequent renewal. The lattice data are per generator. -/
namespace BanajiYu.Signed
open Set Filter MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

structure LatticePresentation (g : ℝ) (μ : Measure ℝ) where
  sys : Similarities
  w : Fin sys.count → ℝ≥0
  positive : ∀ j, 0 < w j
  total : ∑ j,w j = 1
  prob : IsProbabilityMeasure μ
  invariant : μ = ∑ j,(w j : ℝ≥0∞) • μ.map (sys.act j)
  ticks : Fin sys.count → ℕ
  tick_positive : ∀ j, 0 < ticks j
  contraction : ∀ j, |sys.slope j| = Real.exp (-(ticks j : ℝ)*g)

variable {k : ℕ} {g : ℝ} {μ : Fin (k+1) → Measure ℝ}

def presented (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ) (i : Fin (k+1)) :=
  coordinateOf (A i).sys n g (A i).ticks (A i).tick_positive (A i).contraction

def symbolLaw {η : Measure ℝ} (A : LatticePresentation g η) : PMF (Fin A.sys.count) :=
  PMF.ofFintype (fun j => (A.w j : ℝ≥0∞)) (by exact_mod_cast A.total)

def originalWeights (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ) : Weights (presented A n) :=
  fun i => symbolLaw (A i)

theorem original_presentation_gap (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ)
    (hg : 0 < g) (p : ℕ) (hp : 0 < p) (hpos : ∀ i, (μ i).support ⊆ Ioi 0)
    (hκ : ∀ i, 0 < lowerCorrelationDimension (μ i)) :
    ∃ D > (0:ℝ), ∀ᵐ x ∂Measure.pi μ, ∀ P : Paths (presented A n),
      ExponentialGap ((p:ℝ)*g) D (digit (presented A n) P p (fun i => (x i)⁻¹)) :=
  ae_physical_gap _ hg p hp μ (fun i => ⟨(A i).prob,(A i).sys,(A i).w,(A i).positive,
    (A i).total,(A i).invariant⟩) hpos hκ

theorem original_presentation_fine_limit (A : ∀ i,LatticePresentation g (μ i)) (n : ℕ)
    (hg : 0 < g) (p : ℕ) (hp : 0 < p) (hpos : ∀ i, (μ i).support ⊆ Ioi 0)
    (hκ : ∀ i, 0 < lowerCorrelationDimension (μ i)) :
    let V := presented A n
    let wgt := originalWeights A n
    ∃ D > (0:ℝ), ∀ᵐ x ∂Measure.pi μ, ∀ (initial : Paths V) (diam : ℝ) (_ : 1 ≤ diam)
      (q : ℕ) (_ : D / ((p:ℝ)*g) < ((q+1:ℕ):ℝ)), ∀ᵐ ω ∂draws V wgt,
      Tendsto (fun l : ℕ => fineBits diam ((p:ℝ)*g) q
        (digit V (fromDraws V initial ω) p (fun i => (x i)⁻¹))
        (strideLaw (cuts V (fromDraws V initial ω) p) (probabilities V (fromDraws V initial ω))) l / l)
        atTop (𝓝 (rate V wgt)) :=
  physical_fine_limit _ _ hg p hp μ (fun i => ⟨(A i).prob,(A i).sys,(A i).w,(A i).positive,
    (A i).total,(A i).invariant⟩) hpos hκ

/-- A different ordering within the disclosed thin type gives exactly the same
thick translation, even when the common thin contraction is negative. -/
theorem thin_order_invariant {ι : Type*} (S : System ι) {n : ℕ} (R U : Rule ι n)
    (ht : kind R.thin = kind U.thin) (w : Word ι n) :
    thickOffset (S := S) R w = thickOffset (S := S) U w := by
  simp only [thickOffset,scale_eq_of_type S ht]

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.original_presentation_gap
#print axioms BanajiYu.Signed.original_presentation_fine_limit
#print axioms BanajiYu.Signed.thin_order_invariant
