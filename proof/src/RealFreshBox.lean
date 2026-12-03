import RealTypical

/-! Restricting the actual path to a small entrance interval recovers the
fresh original law of the entire raw rule stream. -/
namespace BanajiYu.Signed.RealClock
open Set Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) {n : ℕ}

def stream (w : State S n) := w.rule
omit [Fintype ι] in
theorem measurable_stream : Measurable (stream (n := n) S) := measurable_recorded.fst

def floorRoof (q : PMF (Rule ι n)) : ℝ :=
  let _ne : Nonempty (Rule ι n) := ⟨Classical.choose q.support_nonempty⟩
  (univ : Finset (Rule ι n)).inf' univ_nonempty (roof S)

theorem floorRoof_pos (q : PMF (Rule ι n)) : 0 < floorRoof S q := by
  let _ne : Nonempty (Rule ι n) := ⟨Classical.choose q.support_nonempty⟩
  change 0 < (univ : Finset (Rule ι n)).inf' univ_nonempty (roof S)
  exact (lt_inf'_iff (univ_nonempty : (univ : Finset (Rule ι n)).Nonempty)).mpr fun R _ => roof_pos S R

theorem floorRoof_le (q : PMF (Rule ι n)) (R : Rule ι n) : floorRoof S q ≤ roof S R :=
  inf'_le _ (mem_univ R)

def entranceSlice (q : PMF (Rule ι n)) : Set (State S n) := fun w => w.age ∈ Ico 0 (floorRoof S q)
def entranceMass (q : PMF (Rule ι n)) := (timeMass S q)⁻¹*ENNReal.ofReal (floorRoof S q)

theorem entranceMass_ne (q : PMF (Rule ι n)) : entranceMass S q ≠ 0 :=
  mul_ne_zero (ENNReal.inv_ne_zero.mpr (timeMass_ne_top S q)) (ENNReal.ofReal_pos.mpr (floorRoof_pos S q)).ne'

theorem original_fresh_box (q : PMF (Rule ι n)) :
    ((stationaryCoordinate S q).restrict (entranceSlice S q)).map (stream S) =
      entranceMass S q • digitMeasure (fun _ : ℕ => q) := by
  ext E mE
  rw [Measure.map_apply (measurable_stream S) mE,Measure.restrict_apply ((measurable_stream S) mE)]
  have box : (stream S ⁻¹' E) ∩ entranceSlice S q =
      entrance S ⁻¹' ((Prod.fst ⁻¹' E : Set (Marked ι n)) ×ˢ Ico 0 (floorRoof S q)) := rfl
  rw [box,original_entrance_box S q (measurable_fst mE) le_rfl (fun x _ => floorRoof_le S q (x.1 0))]
  have val : freshBase q (Prod.fst ⁻¹' E)=(digitMeasure (fun _ : ℕ => q)) E := by
    rw [← Measure.map_apply measurable_fst mE,freshBase,Measure.map_fst_prod,measure_univ,one_smul]
  rw [val,sub_zero,Measure.smul_apply,smul_eq_mul,entranceMass]
  ac_rfl

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_fresh_box
