import PalmBalance

/-! Invariance of time occupation on a suspension, including advances that
cross any finite number of original renewals. -/
namespace BanajiYu.Signed.Palm
open Set MeasureTheory
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem occupation_preserving (ρ : Measure X) [IsProbabilityMeasure ρ] {F : X → X}
    (pres : MeasurePreserving F ρ ρ) {L : X → ℝ} (mL : Measurable L) (hL : ∀ x,0≤L x)
    {O : X × ℝ → Y} (mO : Measurable O)
    (ret : ∀ x u,0≤u → O (x,u+L x)=O (F x,u)) {t : ℝ} (ht : 0≤t)
    {T : Y → Y} (mT : Measurable T) (sem : ∀ x u,0≤u → T (O (x,u))=O (x,u+t)) :
    MeasurePreserving T (occupation ρ L O) (occupation ρ L O) := by
  classical
  refine ⟨mT,?_⟩
  ext E mE
  let f := fun (z : X × ℝ) => E.indicator (fun _ => (1:ℝ≥0∞)) (O z)
  have mf : Measurable f := (measurable_const.indicator mE).comp mO
  let J := fun x : X => ∫⁻ u in Ico 0 t,f (x,u)
  have mJ : Measurable J := Measurable.lintegral_prod_right' (ν := volume.restrict (Ico 0 t)) mf
  have finite : (∫⁻ x,J x ∂ρ) ≠ ⊤ := by
    have ub (x : X) : J x ≤ ENNReal.ofReal t := by
      calc
        J x ≤ ∫⁻ _u in Ico 0 t,(1:ℝ≥0∞) := lintegral_mono fun u => by
          by_cases h : O (x,u) ∈ E <;> simp [f,h]
        _ = ENNReal.ofReal t := by simp [Real.volume_Ico]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ := ρ) ub)
  let A := fun x : X => ∫⁻ u in Ico 0 (L x),f (x,u+t)
  let B := fun x : X => ∫⁻ u in Ico 0 (L x),f (x,u)
  have balance (x : X) : A x+J x = B x+J (F x) := by
    apply (cycle_balance (fun u => f (x,u)) (mf.comp measurable_prodMk_left) (hL x) ht).trans
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ico
    intro u hu
    change E.indicator _ (O (x,u+L x))=E.indicator _ (O (F x,u))
    rw [ret x u hu.1]
  have same : (∫⁻ x,A x ∂ρ) = ∫⁻ x,B x ∂ρ := by
    apply (ENNReal.add_left_inj finite).mp
    calc
      _ = ∫⁻ x,A x+J x ∂ρ := (lintegral_add_right A mJ).symm
      _ = ∫⁻ x,B x+J (F x) ∂ρ := lintegral_congr balance
      _ = _ := by
        have mjf : Measurable (fun x => J (F x)) := mJ.comp pres.measurable
        rw [lintegral_add_right B mjf,pres.lintegral_comp mJ]
  rw [Measure.map_apply mT mE,occupation_apply ρ mL mO (mT mE),occupation_apply ρ mL mO mE]
  apply Eq.trans _ same
  apply lintegral_congr
  intro x
  apply setLIntegral_congr_fun measurableSet_Ico
  intro u hu
  change (T ⁻¹' E).indicator _ (O (x,u))=E.indicator _ (O (x,u+t))
  rw [← sem x u hu.1]
  by_cases h : T (O (x,u)) ∈ E
  · rw [indicator_of_mem h,indicator_of_mem (show O (x,u) ∈ T ⁻¹' E from h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (show O (x,u) ∉ T ⁻¹' E from h)]

theorem occupation_mass (ρ : Measure X) {L : X → ℝ} (mL : Measurable L) {O : X × ℝ → Y}
    (mO : Measurable O) : occupation ρ L O univ = ∫⁻ x,ENNReal.ofReal (L x) ∂ρ := by
  rw [occupation_apply ρ mL mO MeasurableSet.univ]
  simp [Real.volume_Ico]

end
end BanajiYu.Signed.Palm

#print axioms BanajiYu.Signed.Palm.occupation_preserving
#print axioms BanajiYu.Signed.Palm.occupation_mass
