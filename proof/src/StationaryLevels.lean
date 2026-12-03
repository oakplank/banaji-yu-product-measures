import StationaryObserved

/-! Bounds for the upper rate and upper component mass of any measurable
family of bounded scalar laws on a probability space. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Ω → Measure ℝ) (mn : MeasurableLaw ν) (prob : ∀ w,IsProbabilityMeasure (ν w))

include prob in
omit [IsProbabilityMeasure P] in
theorem obs_nonneg (rad : ℝ) (j : ℕ) : 0 ≤ observation P ν rad j := integral_nonneg fun w => by
  let inst := prob w
  exact (mesh_envelope (ν w) rad j).1

include mn prob in
theorem obs_bounds (rad : ℝ) : 0 ≤ upperRate P ν rad ∧ upperRate P ν rad ≤ Real.log 2 ∧
    (∀ s < upperRate P ν rad, ∃ᶠ j : ℕ in atTop,s < observation P ν rad j / j) ∧
    ∀ s > upperRate P ν rad, ∀ᶠ j : ℕ in atTop,observation P ν rad j / j < s := by
  let H := observation P ν rad
  let C := Real.log (2*(⌈rad⌉₊:ℝ)+1)+1
  have nn (j : ℕ) : 0 ≤ H j / j := div_nonneg (obs_nonneg ν prob rad j) (Nat.cast_nonneg j)
  have co : atTop.IsCoboundedUnder (· ≤ ·) (fun j : ℕ => H j / j) := isCoboundedUnder_le_of_le _ nn
  have h (j : ℕ) : H j ≤ j*Real.log 2+C := by
    have hpoint (ω : Ω) : meshH (ν ω) rad j ≤ j*Real.log 2+C := by
      let inst := prob ω
      simpa only [C,add_assoc] using (mesh_envelope (ν ω) rad j).2
    calc
      _ ≤ ∫ _ : Ω, j*Real.log 2+C ∂P := integral_mono (mesh_int _ mn prob rad j) (integrable_const _) hpoint
      _ = _ := by simp
  have env : ∀ᶠ j : ℕ in atTop, H j/j ≤ Real.log 2 + C/j := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    apply (div_le_div_of_nonneg_right (h j) hj'.le).trans_eq
    rw [add_div,mul_div_cancel_left₀ _ hj'.ne']
  have lim : Tendsto (fun j : ℕ => Real.log 2+C/j) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C)
  have bdd : atTop.IsBoundedUnder (· ≤ ·) (fun j : ℕ => H j/j) := by
    apply isBoundedUnder_of_eventually_le (a := Real.log 2+1)
    filter_upwards [env,lim.eventually_lt_const (show Real.log 2 < Real.log 2+1 by linarith)] with j hr he
    exact hr.trans he.le
  have nonneg := le_limsup_of_frequently_le (Eventually.of_forall nn).frequently bdd
  have cap : limsup (fun j : ℕ => H j/j) atTop ≤ Real.log 2 := by
    apply le_of_forall_gt
    intro s hs
    obtain ⟨t,ht,hts⟩ := exists_between hs
    apply lt_of_le_of_lt _ hts
    apply limsSup_le_of_le co
    change ∀ᶠ j : ℕ in atTop, H j/j ≤ t
    filter_upwards [env,lim.eventually_lt_const ht] with j hr he
    exact hr.trans he.le
  exact ⟨nonneg,cap,fun _ hs => frequently_lt_of_lt_limsup co hs,fun _ hs => eventually_lt_of_limsup_lt hs bdd⟩

include mn prob in
theorem upper_int (rad U : ℝ) (j m : ℕ) : Integrable (fun w => upperMass (ν w) rad U j m) P := by
  classical
  let V := fun w => table (ν w) (mesh j) (mesh (j+m)) (cells rad j) (cells rad (j+m))
  have mp (i v) : Measurable (fun w => V w i v) := table_meas ν mn ..
  have mr (i) : Measurable (fun w => row (V w) i) := univ.measurable_fun_sum fun v _ => mp i v
  have me (i) : Measurable (fun w => entropy (V w) i) := univ.measurable_fun_sum fun v _ =>
    Real.continuous_negMulLog.measurable.comp ((mp i v).div (mr i))
  apply integrable_finsetSum
  intro i _
  have h : Integrable (fun w => row (V w) i) P := by
    apply integrable_finsetSum
    intro v _
    apply integrable_of_range (mp i v) (C := 1)
    intro w
    let inst := prob w
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  exact h.indicator (measurableSet_le measurable_const (me i))

include mn prob in
theorem weighted_upper {μ : Measure Ω} [IsProbabilityMeasure μ] {rad L U err : ℝ}
    (env : ∀ w,∀ᵐ x ∂(ν w),|x| ≤ rad) (hL : 0≤L) (hU : L<U) (n m : ℕ)
    (low : ∀ j < n, (∫ w,loss (ν w) rad L j m ∂μ) ≤ err) :
    (∑ j ∈ range n, ∫ w,upperMass (ν w) rad U j m ∂μ)*(U-L) ≤
      (∑ v ∈ range m, (observation μ ν rad (n+v)-observation μ ν rad v))-n*L+n*err := by
  classical
  let top := fun j ω => upperMass (ν ω) rad U j m
  let H := fun j ω => meshH (ν ω) rad j
  let D := fun j ω => loss (ν ω) rad L j m
  have it (j) : Integrable (top j) μ := upper_int ν mn prob rad U j m
  have ih (j) : Integrable (H j) μ := mesh_int ν mn prob rad j
  have idf (j) : Integrable (D j) μ :=
    integrable_of_range (loss_meas ν mn rad L j m) (fun w => @loss_bounds (ν w) (prob w) _ _ (env w) hL j m)
  have ib (v) : Integrable (fun ω => H (n+v) ω-H v ω) μ := (ih _).sub (ih _)
  have h (ω) : (∑ j ∈ range n, top j ω)*(U-L) ≤
      (∑ v ∈ range m, (H (n+v) ω - H v ω))-n*L+(∑ j ∈ range n, D j ω) := by
    let inst := prob ω
    simpa only [top,H,D,upperMass,loss,sum_filter] using
      high_component_mass (ν ω) rad (env ω) n m hU
  have main := integral_mono ((integrable_finsetSum _ fun j _ => it j).mul_const (U-L))
    (((integrable_finsetSum _ fun v _ => ib v).sub (integrable_const (n*L))).add
      (integrable_finsetSum _ fun j _ => idf j)) h
  change (∫ ω, (∑ j ∈ range n, top j ω)*(U-L) ∂μ) ≤
    ∫ ω, ((∑ v ∈ range m, (H (n+v) ω-H v ω))-n*L)+(∑ j ∈ range n, D j ω) ∂μ at main
  have isub : Integrable (fun ω => (∑ v ∈ range m, (H (n+v) ω-H v ω))-n*L) μ :=
    (integrable_finsetSum _ fun v _ => ib v).sub (integrable_const _)
  rw [integral_mul_const,integral_finsetSum _ (fun j _ => it j),
    integral_add isub
      (integrable_finsetSum _ fun j _ => idf j),
    integral_sub (integrable_finsetSum _ fun v _ => ib v) (integrable_const _),
    integral_finsetSum _ (fun v _ => ib v),integral_finsetSum _ (fun j _ => idf j)] at main
  simp only [integral_sub (ih _) (ih _),integral_const,probReal_univ,one_smul] at main
  have den : (∑ j ∈ range n, ∫ ω, D j ω ∂μ) ≤ n*err := by
    calc
      _ ≤ ∑ _j ∈ range n, err := sum_le_sum fun j hj => low j (mem_range.mp hj)
      _ = _ := by simp
  exact main.trans (add_le_add le_rfl den)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.obs_bounds
#print axioms BanajiYu.Stationary.weighted_upper
