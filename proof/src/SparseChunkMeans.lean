import OriginalThinMarks
import ChartAverages
import DigitPushforward

/-! Empty chunks have their exact Bernoulli probability. The same path
has this asymptotic frequency in every long window whose starting index
is bounded by a fixed multiple of the window length. -/
namespace BanajiYu.Signed.Peaks
open Finset Set Filter MeasureTheory ProbabilityTheory Prefix TailMass Components
open scoped ENNReal BigOperators Topology
noncomputable section

theorem moving_upper (f : ℕ → ℝ) (J : ℝ)
    (mean : Tendsto (fun n : ℕ => (∑ i ∈ range n,f i)/n) atTop (𝓝 J)) {D ε : ℝ} (hD : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,∀ m : ℕ,(j:ℝ) ≤ D*m → (∑ i ∈ range m,f (j+i)) ≤ (m:ℝ)*(J+ε) := by
  let S := fun n : ℕ => ∑ i ∈ range n,f i
  let δ := ε/(2*D+1)
  have den : 0 < 2*D+1 := by positivity
  have dpos : 0 < δ := div_pos he den
  have mul : δ*(2*D+1)=ε := div_mul_cancel₀ _ den.ne'
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp mean δ dpos
  filter_upwards [eventually_ge_atTop (K+1)] with j hj
  intro m h
  have est (n : ℕ) (hn : K+1 ≤ n) : |S n-n*J| ≤ (n:ℝ)*δ := by
    have part := hK n (show K ≤ n by omega)
    change |S n/n-J| < δ at part
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have eqn : S n/n-J=(S n-n*J)/n := by field_simp
    rw [eqn,abs_div,abs_of_pos np,div_lt_iff₀ np] at part
    linarith
  have start := (abs_le.mp (est j hj)).1
  have last := (abs_le.mp (est (j+m) (by omega))).2
  rw [show S (j+m)=S j+∑ i ∈ range m,f (j+i) from sum_range_add ..,Nat.cast_add] at last
  nlinarith only [start,last,mul_le_mul_of_nonneg_right h dpos.le,congrArg (fun z : ℝ => z*m) mul]

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

def emptyPay (v : R) (h : ℕ) (w : Fin h → R) : ℝ := by classical exact if ∀ i,w i ≠ v then 1 else 0

def emptyRate (q : PMF R) (v : R) := (q.toMeasure {v}ᶜ).toReal

omit [Fintype R] in
theorem emptyRate_lt (q : PMF R) (v : R) (pos : 0 < q v) : emptyRate q v < 1 := by
  rw [emptyRate,← measureReal_def,probReal_compl_eq_one_sub (measurableSet_singleton v),
    measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  linarith [ENNReal.toReal_pos pos.ne' (q.apply_ne_top v)]

theorem empty_mean (q : PMF R) (v : R) (h : ℕ) :
    (∑ u,(iidWord q h u).toReal*emptyPay v h u)=emptyRate q v^h := by
  classical
  let E : Set (Fin h → R) := Set.univ.pi (fun _ => {v}ᶜ)
  let Q := iidWord q h
  have mE : MeasurableSet E := MeasurableSet.univ_pi (fun _ => (measurableSet_singleton v).compl)
  have test : emptyPay v h=E.indicator (fun _ => (1:ℝ)) := by
    funext w
    simp only [emptyPay,Set.indicator,E,Set.mem_univ_pi,Set.mem_compl_iff,Set.mem_singleton_iff]
  change (∑ u,(Q u).toReal*emptyPay v h u)=_
  rw [← show (∫ u,emptyPay v h u ∂Q.toMeasure)=∑ u,(Q u).toReal*emptyPay v h u from Q.integral_eq_sum _,
    test]
  change (∫ u,E.indicator (1 : (Fin h → R) → ℝ) u ∂Q.toMeasure)=_
  rw [integral_indicator_one mE,measureReal_def]
  rw [show Q.toMeasure=Measure.infinitePi (fun _ : Fin h => q.toMeasure) from Mask.product_word _,
    Measure.infinitePi_eq_pi,Measure.pi_pi]
  simp only [prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow,emptyRate]

theorem iid_chunk_means (q : PMF R) (v : R) (h : ℕ) [NeZero h] :
    ∀ᵐ w ∂digitMeasure (fun _ : ℕ => q),Tendsto
      (fun n : ℕ => (∑ j ∈ range n,emptyPay v h (fun i : Fin h => w (j*h+i.val)))/n)
      atTop (𝓝 (emptyRate q v^h)) := by
  let p := fun _ : ℕ => q
  let g := fun (w : ℕ → R) (j : ℕ) (i : Fin h) => w (j*h+i.val)
  have mg : Measurable g := Measurable.of_eval fun j => Measurable.of_eval fun i => measurable_pi_apply _
  have eqn : (digitMeasure p).map g=digitMeasure (fun _ : ℕ => iidWord q h) := blocks_law h p
  have mean := iid_reward_mean (iidWord q h) (emptyPay v h)
  rw [empty_mean,← eqn] at mean
  exact ae_of_ae_map mg.aemeasurable mean

theorem all_chunk_windows (q : PMF R) (v : R) :
    ∀ᵐ w ∂digitMeasure (fun _ : ℕ => q),∀ h : ℕ,h ≠ 0 → ∀ D : ℝ,0 ≤ D → ∀ ε > (0:ℝ),
      ∀ᶠ j : ℕ in atTop,∀ m : ℕ,(j:ℝ) ≤ D*m → (∑ i ∈ range m,emptyPay v h (fun z : Fin h => w ((j+i)*h+z.val))) ≤
        (m:ℝ)*(emptyRate q v^h+ε) := by
  apply ae_all_iff.mpr
  intro h
  by_cases zero : h=0
  · exact Eventually.of_forall fun _ ne => (ne zero).elim
  let : NeZero h := ⟨zero⟩
  filter_upwards [iid_chunk_means q v h] with w hw
  exact fun _ _ hd _ he => moving_upper _ _ hw hd he

end
end BanajiYu.Signed.Peaks

#print axioms BanajiYu.Signed.Peaks.empty_mean
#print axioms BanajiYu.Signed.Peaks.all_chunk_windows
