import RealMeasurable
import Mathlib.MeasureTheory.Group.Measure

/-! Occupation during a full renewal interval. Translation by any amount
exchanges two intervals of equal physical length at successive renewals. -/
namespace BanajiYu.Signed.Palm
open Set MeasureTheory
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def strip (L : X → ℝ) : Set (X × ℝ) := {z | z.2 ∈ Ico 0 (L z.1)}
theorem measurable_strip {L : X → ℝ} (mL : Measurable L) : MeasurableSet (strip L) :=
  (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (mL.comp measurable_fst))

def occupation (ρ : Measure X) (L : X → ℝ) (O : X × ℝ → Y) : Measure Y :=
  ((ρ.prod volume).restrict (strip L)).map O

theorem occupation_apply (ρ : Measure X) {L : X → ℝ} (mL : Measurable L)
    {O : X × ℝ → Y} (mO : Measurable O) {E : Set Y} (mE : MeasurableSet E) :
    occupation ρ L O E = ∫⁻ x,∫⁻ u in Ico 0 (L x),E.indicator (fun _ => (1:ℝ≥0∞)) (O (x,u)) ∂volume ∂ρ := by
  rw [occupation,Measure.map_apply mO mE,Measure.restrict_apply (mO mE),
    Measure.prod_apply ((mO mE).inter (measurable_strip mL))]
  apply lintegral_congr
  intro x
  let V := (fun t : ℝ => O (x,t)) ⁻¹' E
  have mV : MeasurableSet V := (mO.comp measurable_prodMk_left) mE
  have charge (u : ℝ) : E.indicator (fun _ => (1:ℝ≥0∞)) (O (x,u)) = V.indicator 1 u := by
    by_cases h : O (x,u) ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (show u ∈ V from h)]; rfl
    · rw [indicator_of_notMem h,indicator_of_notMem (show u ∉ V from h)]
  simp_rw [charge]
  rw [lintegral_indicator_one mV,Measure.restrict_apply mV]
  rfl

theorem translate_interval (f : ℝ → ℝ≥0∞) (mf : Measurable f) (a b t : ℝ) :
    (∫⁻ u in Ico a b,f (u+t)) = ∫⁻ v in Ico (a+t) (b+t),f v := by
  have eqn : (fun u : ℝ => u+t) ⁻¹' Ico (a+t) (b+t) = Ico a b := by ext u; simp
  rw [← eqn]
  exact (measurePreserving_add_right (volume : Measure ℝ) t).setLIntegral_comp_preimage measurableSet_Ico mf

private theorem adjacent (f : ℝ → ℝ≥0∞) {a b c : ℝ} (ab : a≤b) (bc : b≤c) :
    (∫⁻ t in Ico a b,f t)+(∫⁻ t in Ico b c,f t) = ∫⁻ t in Ico a c,f t := by
  rw [← lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,Ico_union_Ico_eq_Ico ab bc]

theorem cycle_balance (f : ℝ → ℝ≥0∞) (mf : Measurable f) {L t : ℝ} (hL : 0≤L) (ht : 0≤t) :
    (∫⁻ u in Ico 0 L,f (u+t))+(∫⁻ u in Ico 0 t,f u) =
      (∫⁻ u in Ico 0 L,f u)+(∫⁻ u in Ico 0 t,f (u+L)) := by
  rw [translate_interval f mf 0 L t,translate_interval f mf 0 t L,zero_add,zero_add,add_comm t L]
  calc
    _ = (∫⁻ u in Ico 0 t,f u)+(∫⁻ u in Ico t (L+t),f u) := add_comm .. 
    _ = ∫⁻ u in Ico 0 (L+t),f u := adjacent f ht (by linarith)
    _ = _ := (adjacent f hL (by linarith)).symm

end
end BanajiYu.Signed.Palm

#print axioms BanajiYu.Signed.Palm.occupation_apply
#print axioms BanajiYu.Signed.Palm.cycle_balance
