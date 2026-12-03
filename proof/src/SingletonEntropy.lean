import PhysicalRenewal
import NaturalEntropy
import CoupledPrefix

/-! The scalar coarse entropy input for a group with one active coordinate.
In this case the physical prefix gap is at the natural scale. -/
namespace BanajiYu.Signed
open Finset Set Filter MeasureTheory Prefix
open scoped ENNReal Topology BigOperators

noncomputable section

instance {ι : Type*} [Fintype ι] {S : System ι} {n q : ℕ} {R : Rule ι n} :
    MeasurableSpace (Choice S q R) := ⊤
instance {ι : Type*} [Fintype ι] {S : System ι} {n q : ℕ} {R : Rule ι n} :
    MeasurableSingletonClass (Choice S q R) := ⟨fun _ => trivial⟩

private theorem normalized_transfer {u v : ℕ → ℝ} {K a : ℝ}
    (close : ∀ᶠ j : ℕ in atTop, |u j-v j| ≤ K)
    (lim : Tendsto (fun j : ℕ => v j / j) atTop (𝓝 a)) :
    Tendsto (fun j : ℕ => u j / j) atTop (𝓝 a) := by
  have hz : Tendsto (fun j : ℕ => (u j-v j)/j) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun j : ℕ => K/j) _ (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [close] with j hj
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0:ℝ) ≤ j from Nat.cast_nonneg j)]
    exact div_le_div_of_nonneg_right hj (Nat.cast_nonneg j)
  simpa only [sub_div,sub_add_cancel,zero_add] using hz.add lim

variable {n : ℕ} {g : ℝ} (V : Fin 1 → Coordinate n g)

theorem singleton_gap (P : Paths V) (p : ℕ) (hg : 0 < g) (e : Fin 1 → ℝ)
    (m : ℕ) (u v : Prefixes V P p m) (hne : u ≠ v) :
    |e 0| * Real.exp (-((p:ℝ)*g))^m ≤
    |Prefix.prefixValue (Real.exp (-((p:ℝ)*g))) (digit V P p e) m u -
     Prefix.prefixValue (Real.exp (-((p:ℝ)*g))) (digit V P p e) m v| := by
  obtain ⟨x,hx⟩ := exists_realization V P p u
  obtain ⟨y,hy⟩ := exists_realization V P p v
  obtain ⟨i,hi⟩ := coordinate_gap V P p hg hne x y hx hy
  rw [Subsingleton.elim i 0] at hi
  rw [prefix_difference V P p e u v x y hx hy,Fin.sum_univ_one,abs_mul,mul_comm _ |e 0|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rwa [← Real.exp_nat_mul,mul_comm (m:ℝ)]

private theorem step_le {ι : Type*} {S : System ι} {L : Lattice S n g} (P : Path L) (p j : ℕ) :
    cut P p (j+1)-cut P p j ≤ p := by
  have inc (r k : ℕ) : elapsed P r + k ≤ elapsed P (r+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := elapsed_strict P (Nat.lt_succ_self (r+k))
      rw [show r+(k+1) = (r+k).succ by omega]
      omega
  by_contra! hn
  have h := (cut_spec P p j).2
  have b := (cut_spec P p (j+1)).1
  have c := inc (cut P p j + 1) p
  have d := (elapsed_strict P).monotone (show cut P p j + 1 + p ≤ cut P p (j+1) by omega)
  rw [Nat.add_mul,one_mul] at b
  omega

private theorem stride_uniform {k : ℕ} (C : Fin (k+1) → Coordinate n g) (P : Paths C) (p j : ℕ) :
    Prefix.strideLaw (cuts C P p) (probabilities C P) j = PMF.uniformOfFintype _ := by
  simp only [Prefix.strideLaw,probabilities,choiceLaw,wordLaw_uniform]

set_option maxHeartbeats 800000 in
/-- A uniform digit bound, including blocks in progress at either grid point. -/
theorem singleton_bounded (p : ℕ) (hg : 0 < g) (e : Fin 1 → ℝ) :
    ∃ M ≥ (0:ℝ), ∀ (P : Paths V) j w, |digit V P p e j w| ≤ M := by
  let C := V 0
  let H : ℕ := ∑ R, C.lattice.ticks R
  let B := ∑ R : Rule (Fin C.size) n, |thickOffset (S := C.sys) R R.thick|
  let U := |e 0| * Real.exp ((H:ℝ)*g) * B
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨(p:ℝ)*U,mul_nonneg p.cast_nonneg hU,?_⟩
  intro P j w
  let path := P 0
  let c := cut path p j
  let d := cut path p (j+1)-c
  simp only [digit,Prefix.strideDigit,Fin.sum_univ_one]
  apply (abs_sum_le_sum_abs _ _).trans
  have per (a : Fin d) : |e 0 * Real.exp ((j:ℝ)*((p:ℝ)*g) + ageTime path -
      Prefix.cumulative (duration path) (c+a)) * translation path (c+a) (w 0 a)| ≤ U := by
    have tail := (real_cut_spec path hg p j).2
    change _ < Prefix.cumulative (duration path) (c+1) at tail
    rw [show Prefix.cumulative (duration path) (c+1) =
        Prefix.cumulative (duration path) c + duration path c by exact sum_range_succ _ _] at tail
    have len : duration path c ≤ (H:ℝ)*g := by
      apply mul_le_mul_of_nonneg_right _ hg.le
      exact_mod_cast (single_le_sum (f := C.lattice.ticks) (fun _ _ => Nat.zero_le _) (mem_univ (path.rule c)))
    have pre : Prefix.cumulative (duration path) c ≤ Prefix.cumulative (duration path) (c+a) := by
      rw [time_eq,time_eq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((elapsed_strict path).monotone (by omega))) hg.le
    have amp : Real.exp ((j:ℝ)*((p:ℝ)*g) + ageTime path - Prefix.cumulative (duration path) (c+a)) ≤
        Real.exp ((H:ℝ)*g) := Real.exp_le_exp.mpr (by linarith)
    let R : Rule (Fin C.size) n := ⟨(path.rule (c+a)).thin,(w 0 a).val⟩
    have off := single_le_sum (f := fun r : Rule (Fin C.size) n => |thickOffset (S := C.sys) r r.thick|)
      (fun _ _ => abs_nonneg _) (mem_univ R)
    have pos : |weight path (c+a)| ≠ 0 := (weight_abs path _).trans_ne (Real.exp_pos _).ne'
    rw [abs_mul,abs_mul,Real.abs_exp,translation,abs_mul,abs_mul,sign_abs,one_mul,abs_div,
      abs_abs,div_self pos,one_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left amp (abs_nonneg _)) off (abs_nonneg _) (by positivity)
  calc
    _ ≤ ∑ _ : Fin d, U := sum_le_sum (fun a _ => per a)
    _ = (d:ℝ)*U := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (step_le path p j)) hU

/-- The infinite single-coordinate thick law has its actual dyadic entropy rate.
At a resolving fine mesh the proof bounds the unnormalized excess by a constant. -/
theorem singleton_full_entropy (wgt : Weights V) (hg : 0 < g) (p : ℕ) (hp : 0 < p)
    (μ : Fin 1 → Measure ℝ) (hm : ∀ i, SelfSimilarLaw (μ i))
    (hpos : ∀ i, (μ i).support ⊆ Ioi 0) (hκ : ∀ i, 0 < lowerCorrelationDimension (μ i)) :
    ∀ᵐ x ∂Measure.pi μ, ∀ initial : Paths V, ∀ᵐ ω ∂draws V wgt,
      Tendsto (fun l : ℕ => Prefix.dyadicBits (Prefix.fullScalarLaw (Real.exp (-((p:ℝ)*g)))
        (digit V (fromDraws V initial ω) p (fun i => (x i)⁻¹))
        (Prefix.strideLaw (cuts V (fromDraws V initial ω) p) (probabilities V (fromDraws V initial ω)))) l / l)
        atTop (𝓝 (rate V wgt)) := by
  let T := (p:ℝ)*g
  have hT : 0 < T := mul_pos (by exact_mod_cast hp) hg
  obtain ⟨D,_,fine⟩ := physical_fine_limit V wgt hg p hp μ hm hpos hκ
  obtain ⟨D',_,gaps⟩ := ae_physical_gap V hg p hp μ hm hpos hκ
  let q := ⌈max D D' / T⌉₊
  have index : max D D'/T < ((q+1:ℕ):ℝ) := by
    have := Nat.le_ceil (max D D'/T)
    push_cast
    dsimp [q]
    linarith
  have hq := (div_le_div_of_nonneg_right (le_max_left D D') hT.le).trans_lt index
  have hq' := (div_le_div_of_nonneg_right (le_max_right D D') hT.le).trans_lt index
  let inst (i) : IsProbabilityMeasure (μ i) := (hm i).1
  have nz0 : ∀ᵐ x ∂μ 0, x ≠ 0 := by
    filter_upwards [(μ 0).support_mem_ae] with x hx using (hpos 0 hx).ne'
  have nz : ∀ᵐ x ∂Measure.pi μ, x 0 ≠ 0 := (measurePreserving_eval μ 0).quasiMeasurePreserving.ae nz0
  filter_upwards [fine,gaps,nz] with x hf hgaps hnz
  intro initial
  let e := fun i => (x i)⁻¹
  obtain ⟨M,hM,hbound⟩ := singleton_bounded V p hg e
  let R := max 1 (M/(1-Real.exp (-T)))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 1 ≤ 2*R := by linarith [show 1 ≤ R from le_max_left _ _]
  filter_upwards [hf initial (2*R) hd q hq] with ω hω
  let P := fromDraws V initial ω
  let ds := digit V P p e
  let ps := Prefix.strideLaw (cuts V P p) (probabilities V P)
  let C := Prefix.fineBits (2*R) T 0 ds ps
  let F := Prefix.fineBits (2*R) T q ds ps
  have hps : ps = fun j => PMF.uniformOfFintype _ := funext (stride_uniform V P p)
  have hfull := Prefix.coarse_prefix_error hT hR hM ds ps (hbound P) (le_max_right _ _)
  have fineWords := Prefix.eventually_fine_entropy hd hT q hq' ds ps (hgaps P)
  obtain ⟨K,_,hc⟩ := natural_coarse_loss (by linarith : 0 < 2*R) hT (abs_pos.mpr (inv_ne_zero hnz))
    ds (singleton_gap V P p hg e)
  have close : ∀ᶠ l in atTop, |C l-F l| ≤ K := by
    filter_upwards [hc,fineWords] with l hcl hfl
    change |Prefix.fineBits _ _ 0 ds ps l - Prefix.fineBits _ _ q ds ps l| ≤ K
    rw [hfl,hps]
    exact hcl
  have lim := normalized_transfer close hω
  refine normalized_transfer (K := Real.log 3 / Real.log 2) ?_ lim
  apply Eventually.of_forall
  intro l
  rw [abs_sub_comm]
  exact hfull l

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.singleton_gap
#print axioms BanajiYu.Signed.singleton_bounded
#print axioms BanajiYu.Signed.singleton_full_entropy

