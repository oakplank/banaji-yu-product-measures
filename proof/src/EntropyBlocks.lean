import TailInformation

/-! Arbitrarily long blocks of conditional scalar digits. Regrouping preserves
the entire probability law and the normalized tail radius. -/
namespace BanajiYu.TailMass
open Finset MeasureTheory BanajiYu.Prefix
open scoped ENNReal BigOperators
noncomputable section

variable {D : ℕ → Type*} [∀ j, Fintype (D j)] [∀ j, MeasurableSpace (D j)]
  [∀ j, MeasurableSingletonClass (D j)] (N : ℕ)

abbrev Block (D : ℕ → Type*) (N j : ℕ) := (i : Fin N) → D (j*N+i)

def blockLaw (p : (j : ℕ) → PMF (D j)) (j : ℕ) : PMF (Block D N j) :=
  wordLaw (fun i : Fin N => p (j*N+i))

def blockDigit (b : ℝ) (d : (j : ℕ) → D j → ℝ) (j : ℕ) (w : Block D N j) :=
  ∑ i : Fin N, b^i.val*d (j*N+i) (w i)

private lemma pi_wordLaw {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i,Fintype (A i)]
    [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] (p : (i : ι) → PMF (A i)) :
    Measure.infinitePi (fun i => (p i).toMeasure) = (wordLaw p).toMeasure := by
  apply Measure.ext_of_singleton
  intro w
  simp only [Measure.infinitePi_eq_pi, Measure.pi_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), wordLaw_apply]

/-- Independent non-overlapping blocks have precisely the required finite
word measures; the digit alphabet may differ at every position. -/
theorem blocks_law [NeZero N] (p : (j : ℕ) → PMF (D j)) :
    (digitMeasure p).map (fun w (j : ℕ) (i : Fin N) => w (j*N+i)) = digitMeasure (blockLaw N p) := by
  let e : (Σ _ : ℕ, Fin N) ≃ ℕ := (Equiv.sigmaEquivProd ℕ (Fin N)).trans (Nat.divModEquiv N).symm
  let E := MeasurableEquiv.piCongrLeft D e
  let F := MeasurableEquiv.piCurry (fun (j : ℕ) (i : Fin N) => D (j*N+i))
  have hE : (digitMeasure p).map E.symm = Measure.infinitePi (fun z => (p (e z)).toMeasure) :=
    ((E.map_apply_eq_iff_map_symm_apply_eq.mp (Measure.infinitePi_map_piCongrLeft _ e))).symm
  change (digitMeasure p).map (F ∘ E.symm) = _
  rw [← Measure.map_map F.measurable E.symm.measurable]
  apply (congrArg (fun ν => Measure.map F ν) hE).trans
  have hF := Measure.infinitePi_map_piCurry (fun (j : ℕ) (i : Fin N) => (p (j*N+i)).toMeasure)
  apply hF.trans
  unfold digitMeasure blockLaw
  congr 1
  funext j
  exact pi_wordLaw _

/-- The geometric support bound holds for any list of N digits. -/
theorem finite_block_bound {b R : ℝ} (hb : 0 < b) (x : Fin N → ℝ)
    (hx : ∀ i, |x i| ≤ R*(1-b)) : |∑ i : Fin N, b^i.val*x i| ≤ R*(1-b^N) := by
  have hgeom := geom_sum_mul b N
  calc
    _ ≤ ∑ i : Fin N, |b^i.val*x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, b^i.val*(R*(1-b)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (pow_pos hb _)]
      exact mul_le_mul_of_nonneg_left (hx i) (pow_nonneg hb.le _)
    _ = _ := by
      rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun i => b^i)]
      linear_combination -R*hgeom

omit [∀ j, Fintype (D j)] [∀ j, MeasurableSpace (D j)] [∀ j, MeasurableSingletonClass (D j)] in
/-- A normalized radius valid before blocking is valid after blocking, uniformly
in the block length. This makes the logarithmic window cost per digit vanish. -/
theorem block_bound {b R : ℝ} (hb : 0 < b)
    (d : (j : ℕ) → D j → ℝ) (hd : ∀ j a, |d j a| ≤ R*(1-b)) (j : ℕ) (w : Block D N j) :
    |blockDigit N b d j w| ≤ R*(1-b^N) := by
  exact finite_block_bound N hb _ (fun i => hd (j*N+i) (w i))

theorem blocked_scalar_law [NeZero N] {b M : ℝ} (hb : 0 < b) (hlt : b < 1)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j)) (hd : ∀ j a, |d j a| ≤ M) :
    fullScalarLaw b d p = fullScalarLaw (b^N) (blockDigit N b d) (blockLaw N p) := by
  let e : (Σ _ : ℕ, Fin N) ≃ ℕ := (Equiv.sigmaEquivProd ℕ (Fin N)).trans (Nat.divModEquiv N).symm
  have mw : Measurable (fun (w : (j : ℕ) → D j) (j : ℕ) (i : Fin N) => w (j*N+i)) :=
    Measurable.of_eval fun j => Measurable.of_eval fun i => measurable_pi_apply _
  have my : Measurable (fun w : (j : ℕ) → Block D N j => ∑' j, (b^N)^j*blockDigit N b d j (w j)) :=
    Measurable.tsum fun j => measurable_const.mul ((measurable_of_finite (blockDigit N b d j)).comp (measurable_pi_apply j))
  rw [fullScalarLaw,fullScalarLaw,← blocks_law N p,Measure.map_map my mw]
  apply congrArg (digitMeasure p).map
  funext w
  let x := fun j => b^j*d j (w j)
  have dom (j : ℕ) : ‖x j‖ ≤ b^j*M := by
    rw [Real.norm_eq_abs,show x j = _ from rfl,abs_mul,abs_of_pos (pow_pos hb j)]
    exact mul_le_mul_of_nonneg_left (hd ..) (pow_nonneg hb.le _)
  have su : Summable x := (Summable.of_nonneg_of_le (fun j => norm_nonneg (x j)) dom
    ((summable_geometric_of_lt_one hb.le hlt).mul_right M)).of_norm
  change (∑' j, x j) = _
  rw [← e.tsum_eq x, Summable.tsum_sigma' (f := fun z => x (e z))
    (fun _ => Summable.of_finite) (e.summable_iff.mpr su)]
  apply tsum_congr
  intro j
  change (∑' i : Fin N, b^(j*N+i)*d (j*N+i) (w (j*N+i))) =
    (b^N)^j*∑ i : Fin N, b^i.val*d (j*N+i) (w (j*N+i))
  rw [tsum_fintype,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add,Nat.mul_comm j N,pow_mul,mul_assoc]

end
end BanajiYu.TailMass

#print axioms BanajiYu.TailMass.blocks_law
#print axioms BanajiYu.TailMass.block_bound
#print axioms BanajiYu.TailMass.blocked_scalar_law
