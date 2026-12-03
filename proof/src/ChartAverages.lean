import ErgodicWindow

/-! On each typical stationary path, all sufficiently late windows whose
length is at least one third of the starting index have the original mean. -/
namespace BanajiYu.Chart
open Finset Set Filter MeasureTheory Stationary
open scoped Topology BigOperators
noncomputable section

theorem moving_averages (f : ℕ → ℝ) (J : ℝ)
    (mean : Tendsto (fun n : ℕ => (∑ i ∈ range n,f i)/n) atTop (𝓝 J)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,∀ n : ℕ,j ≤ 3*n →
      (n:ℝ)*(J-ε) ≤ ∑ i ∈ range n,f (j+i) := by
  let S := fun n : ℕ => ∑ i ∈ range n,f i
  obtain ⟨L,hL⟩ := (Metric.tendsto_atTop.mp mean) (ε/8) (by positivity)
  filter_upwards [eventually_ge_atTop (L+1)] with j hj
  intro n hn
  have est (m : ℕ) (hm : L+1 ≤ m) : |S m-m*J| ≤ (m:ℝ)*(ε/8) := by
    have h := hL m (show L ≤ m by omega)
    change |S m/m-J| < ε/8 at h
    have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    have iden : S m/m-J = (S m-m*J)/m := by field_simp
    rw [iden,abs_div,abs_of_pos mp,div_lt_iff₀ mp] at h
    linarith
  have start := (abs_le.mp (est j hj)).2
  have last := (abs_le.mp (est (j+n) (by omega))).1
  have all : S (j+n)=S j+∑ i ∈ range n,f (j+i) := sum_range_add ..
  have length : (j:ℝ) ≤ 3*n := by exact_mod_cast hn
  rw [all,Nat.cast_add] at last
  nlinarith [mul_le_mul_of_nonneg_right length hε.le,mul_nonneg (Nat.cast_nonneg n) hε.le]

theorem moving_birkhoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω}
    (erg : Ergodic T P) {f : Ω → ℝ} (ig : Integrable f P) :
    ∀ᵐ w ∂P,∀ ε > (0:ℝ),∀ᶠ j : ℕ in atTop,∀ n : ℕ,j ≤ 3*n →
      (n:ℝ)*((∫ v,f v ∂P)-ε) ≤ ∑ i ∈ range n,f (T^[j+i] w) := by
  filter_upwards [FractalGeometry.Ergodic.birkhoff_ergodic erg ig] with w hw
  intro ε hε
  apply moving_averages (fun i => f (T^[i] w)) _ _ hε
  simpa only [birkhoffAverage,birkhoffSum,smul_eq_mul,div_eq_inv_mul] using hw

theorem countable_moving_birkhoff {Ω J : Type*} [Countable J] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (erg : ∀ m : ℕ,m ≠ 0 → Ergodic (T^[m]) P)
    (f : J → ℕ → Ω → ℝ) (ig : ∀ θ m,Integrable (f θ m) P) :
    ∀ᵐ w ∂P,∀ θ (m : ℕ),m ≠ 0 → ∀ ε > (0:ℝ),∀ᶠ j : ℕ in atTop,∀ n : ℕ,j ≤ 3*n →
      (n:ℝ)*((∫ v,f θ m v ∂P)-ε) ≤ ∑ i ∈ range n,f θ m (((T^[m])^[j+i]) w) := by
  apply ae_all_iff.mpr
  intro θ
  apply ae_all_iff.mpr
  intro m
  by_cases hm : m=0
  · exact Eventually.of_forall fun _ ne => (ne hm).elim
  · exact (moving_birkhoff (erg m hm) (ig θ m)).mono fun _ h _ => h

end
end BanajiYu.Chart

#print axioms BanajiYu.Chart.countable_moving_birkhoff

