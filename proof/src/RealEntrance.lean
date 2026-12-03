import RealStationary

/-! The stationary law in the original rule, sign and age coordinates.
On every interval below the first roof it gives the genuine fresh rule law
times ordinary length and the same normalization for all histories. -/
namespace BanajiYu.Signed.RealClock
open Set MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) {n : ℕ}

def entrance (P : State S n) : Marked ι n × ℝ := ((P.rule,P.reflected),P.age)

omit [Fintype ι] in
theorem measurable_entrance : Measurable (entrance (n := n) S) :=
  (measurable_recorded.fst.prodMk measurable_reflected).prodMk measurable_age

theorem original_entrance {z : Marked ι n × ℝ} (hz : z ∈ Palm.strip (sourceRoof S)) :
    entrance S (orbit S z)=z := by
  obtain ⟨x,u⟩ := z
  obtain ⟨hu,hl⟩ := hz
  change 0≤u at hu
  change u<sourceRoof S x at hl
  have first : elapsed (start S x) 1=sourceRoof S x := by
    rw [show (1:ℕ)=0+1 from rfl,elapsed_succ,elapsed_zero,zero_add]
    rfl
  have c : cut (start S x) u=0 := by
    apply cut_unique
    · simpa only [elapsed_zero,start,zero_add] using hu
    · change 0+u < elapsed (start S x) 1
      rw [zero_add,first]
      exact hl
  rcases x with ⟨r,b⟩
  change entrance S (advance (start S (r,b)) (max u 0) _) = ((r,b),u)
  simp only [max_eq_left hu]
  simp only [entrance,advance,c,Nat.zero_add,weight_zero,not_lt_of_ge zero_le_one,ite_false,elapsed_zero,
    sub_zero]
  change ((r,b),0+u)=((r,b),u)
  rw [zero_add]

theorem original_entrance_law (q : PMF (Rule ι n)) :
    (stationaryCoordinate S q).map (entrance S) =
      (timeMass S q)⁻¹ • ((freshBase q).prod volume).restrict (Palm.strip (sourceRoof S)) := by
  let m := ((freshBase q).prod volume).restrict (Palm.strip (sourceRoof S))
  have iden : entrance S ∘ orbit S =ᵐ[m] id :=
    (ae_restrict_mem (Palm.measurable_strip (measurable_sourceRoof S))).mono fun _ h => original_entrance S h
  rw [stationaryCoordinate,Measure.map_smul,Palm.occupation,Measure.map_map (measurable_entrance S) (measurable_orbit S),
    Measure.map_congr iden,Measure.map_id]
  exact (measurable_entrance S).aemeasurable

theorem original_entrance_box (q : PMF (Rule ι n)) {E : Set (Marked ι n)} (mE : MeasurableSet E)
    {a b : ℝ} (ha : 0≤a) (room : ∀ x ∈ E,b ≤ sourceRoof S x) :
    stationaryCoordinate S q ((entrance S) ⁻¹' (E ×ˢ Ico a b)) =
      (timeMass S q)⁻¹*(freshBase q E)*ENNReal.ofReal (b-a) := by
  have incl : E ×ˢ Ico a b ⊆ Palm.strip (sourceRoof S) :=
    fun z hz => ⟨ha.trans hz.2.1,hz.2.2.trans_le (room z.1 hz.1)⟩
  rw [← Measure.map_apply (measurable_entrance S) (mE.prod measurableSet_Ico),original_entrance_law,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (mE.prod measurableSet_Ico),inter_eq_left.mpr incl,
    Measure.prod_prod,Real.volume_Ico,mul_assoc]

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_entrance_law
#print axioms BanajiYu.Signed.RealClock.original_entrance_box
