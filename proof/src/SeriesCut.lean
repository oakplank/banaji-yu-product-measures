import ScalarComponents
import RetainedSum

/-! The component estimate applies to each actual stopped scalar series.
Cutting the independent digits gives a finite prefix and the correctly
shifted sequence of tail laws, including when the laws change with time. -/
namespace BanajiYu.Components
open Finset MeasureTheory ProbabilityTheory BanajiYu.Prefix BanajiYu.TailMass
open scoped ENNReal BigOperators

noncomputable section
variable {D : ℕ → Type*} [∀ j, Fintype (D j)] [∀ j, MeasurableSpace (D j)]
  [∀ j, MeasurableSingletonClass (D j)]

theorem cut_joint (p : (j : ℕ) → PMF (D j)) (n : ℕ) :
    (digitMeasure p).map (fun w => (fun i : Fin n => w i, fun j : ℕ => w (j+n))) =
      (wordLaw (fun i : Fin n => p i)).toMeasure.prod (digitMeasure (fun j => p (j+n))) := by
  let P := digitMeasure p
  let F := fun (w : (j : ℕ) → D j) (i : Fin n) => w i
  let T := fun (w : (j : ℕ) → D j) (j : ℕ) => w (j+n)
  let V := fun (j : ℕ) => MeasurableSpace.comap (fun w : (j : ℕ) → D j => w j) inferInstance
  let W := fun (I : Set ℕ) => ⨆ j ∈ I, V j
  let I := Set.Iio n
  have vm (j : ℕ) : V j ≤ (inferInstance : MeasurableSpace ((j : ℕ) → D j)) := (measurable_pi_apply j).comap_le
  have piMeas (J : Set ℕ) (j : ℕ) (hj : j ∈ J) :
      Measurable[W J] (fun w : (i : ℕ) → D i => w j) :=
    Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  have mf : Measurable[W I] F := by
    let inst : MeasurableSpace ((j : ℕ) → D j) := W I
    exact Measurable.of_eval fun i => piMeas I i i.isLt
  have mt : Measurable[W Iᶜ] T := by
    let inst : MeasurableSpace ((j : ℕ) → D j) := W Iᶜ
    exact Measurable.of_eval fun j => piMeas Iᶜ (j+n) (show ¬ j+n < n by omega)
  have fraw : Measurable F := Measurable.of_eval fun i => measurable_pi_apply i.val
  have traw : Measurable T := Measurable.of_eval fun j => measurable_pi_apply (j+n)
  have iid : iIndepFun (fun (j : ℕ) (w : (i : ℕ) → D i) => w j) P :=
    iIndepFun_infinitePi (P := fun j => (p j).toMeasure) (X := fun _ x => x) (fun _ => measurable_id)
  have iV : iIndep V P := iid
  have ind : IndepFun F T P := indep_of_indep_of_le (indep_iSup_of_disjoint vm iV disjoint_compl_right)
    mf.comap_le mt.comap_le
  have isub := iid.precomp (g := fun j : ℕ => j+n) (by intro i j he; exact Nat.add_right_cancel he)
  have ht : P.map T = digitMeasure (fun j => p (j+n)) := by
    rw [show P.map T = _ from isub.map_fun_eq_infinitePi_map₀ traw.aemeasurable]
    unfold digitMeasure
    congr 1
    funext j
    exact Measure.infinitePi_map_eval _ (j+n)
  exact (ind.map_prod_eq_prod_map_map fraw.aemeasurable traw.aemeasurable).trans
    (by rw [ht,show P.map F = _ from first_word_measure p n])

def scalar (b : ℝ) (d : (j : ℕ) → D j → ℝ) (w : (i : ℕ) → D i) := ∑' j, b^j*d j (w j)

theorem cut_law {b M : ℝ} (hb : 0 < b) (hlt : b < 1)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j)) (hd : ∀ j a, |d j a| ≤ M) (n : ℕ) :
    fullScalarLaw b d p =
      affineLaw (wordLaw (fun i : Fin n => p i)) (digitMeasure (fun j => p (j+n)))
        (prefixValue b d n) (b^n) (scalar b (fun j => d (j+n))) := by
  let Z := fun (w : (i : ℕ) → D i) => (fun i : Fin n => w i, fun j : ℕ => w (j+n))
  have mz : Measurable Z := (Measurable.of_eval fun i => measurable_pi_apply i.val).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (j+n))
  have mt : Measurable (scalar b (fun j => d (j+n))) := Measurable.tsum fun j => measurable_const.mul
    ((measurable_of_finite _).comp (measurable_pi_apply j))
  have ma : Measurable fun z : Word D n × ((j : ℕ) → D (j+n)) =>
      prefixValue b d n z.1+b^n * scalar b (fun j => d (j+n)) z.2 :=
    ((measurable_of_finite (prefixValue b d n)).comp measurable_fst).add
      ((measurable_const (a := b^n)).mul (mt.comp measurable_snd))
  rw [affineLaw,← cut_joint p n,Measure.map_map ma mz]
  apply congrArg (digitMeasure p).map
  funext w
  let x := fun j => b^j*d j (w j)
  have dom (j : ℕ) : ‖x j‖ ≤ b^j*M := by
    rw [Real.norm_eq_abs,show x j = b^j*d j (w j) from rfl,abs_mul,abs_of_pos (pow_pos hb j)]
    exact mul_le_mul_of_nonneg_left (hd ..) (pow_nonneg hb.le _)
  have su : Summable x := (Summable.of_nonneg_of_le (fun j => norm_nonneg (x j)) dom
    ((summable_geometric_of_lt_one hb.le hlt).mul_right M)).of_norm
  change (∑' j, x j) = prefixValue b d n _ + b^n*∑' j, b^j*d (j+n) (w (j+n))
  rw [← su.sum_add_tsum_nat_add n, ← tsum_mul_left]
  apply congrArg₂ (· + ·)
  · exact (Fin.sum_univ_eq_sum_range x n).symm
  · exact tsum_congr fun j => by dsimp [x]; rw [pow_add]; ring

/-- The table is computed from the original infinite scalar law. The coarse
stop n and the future word length k are independent choices. -/
theorem stopped_deficit {b M B c H h t : ℝ}
    (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M)
    (d : (j : ℕ) → D j → ℝ) (p : (j : ℕ) → PMF (D j)) (hd : ∀ j a, |d j a| ≤ M)
    (hi : ∀ j a, info b (d j) (p j) a ≤ B) (hc : 0 < c) (n k K L : ℕ)
    (hK : M/(1-b)+1 ≤ K) (hL : b^n*(M/(1-b)) ≤ L*H)
    (hH : 0 < H) (hh : 0 < h) (hf : h ≤ b^n*b^k)
    (ht : 0 < t) (ht1 : t ≤ 1) (I J : Finset ℤ) :
    let P := table (fullScalarLaw b d p) H h I J
    (∑ i, row P i * max 0 (-Real.log t - entropy P i)) ≤
      (-Real.log t) * (k*(B/2)^2/c^2 + (2*(L:ℝ)+1)*
        (Real.exp (c-∑ j ∈ range k, binEntropy b (d (j+n)) (p (j+n)))*(2*(K:ℝ)+1)^k)/t) := by
  rw [cut_law hb hlt d p hd n]
  exact series_deficit _ _ (pow_pos hb _) hH hh hb hlt hM K L hK hL
    _ _ (fun j => hd (j+n)) (fun j => hi (j+n)) hc k hf ht ht1 I J

end
end BanajiYu.Components

#print axioms BanajiYu.Components.cut_joint
#print axioms BanajiYu.Components.cut_law
#print axioms BanajiYu.Components.stopped_deficit
