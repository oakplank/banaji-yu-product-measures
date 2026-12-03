import PalmInvariant
import SignedSource
import RealSource

/-! The physical occupation law of each actual original signed coordinate.
Their product is stationary at every physical time. -/
namespace BanajiYu.Signed.RealClock
open Set MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) {n : ℕ}

def timeMass (q : PMF (Rule ι n)) := ∫⁻ R,ENNReal.ofReal (roof S R) ∂q.toMeasure
def stationaryCoordinate (q : PMF (Rule ι n)) :=
  (timeMass S q)⁻¹ • Palm.occupation (freshBase q) (sourceRoof S) (orbit S)

theorem timeMass_ne_zero (q : PMF (Rule ι n)) : timeMass S q ≠ 0 := by
  intro h
  have ev := (lintegral_eq_zero_iff (measurable_of_finite (fun R : Rule ι n => ENNReal.ofReal (roof S R)))).mp h
  obtain ⟨R,hR⟩ := ev.exists
  exact (ENNReal.ofReal_pos.mpr (roof_pos S R)).ne' hR

theorem timeMass_ne_top (q : PMF (Rule ι n)) : timeMass S q ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (maxRoof S n)) ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ _R : Rule ι n,ENNReal.ofReal (maxRoof S n) ∂q.toMeasure :=
      lintegral_mono fun R => ENNReal.ofReal_le_ofReal (roof_le_max S n R)
    _ = _ := by simp

theorem original_occupation_mass (q : PMF (Rule ι n)) :
    Palm.occupation (freshBase q) (sourceRoof S) (orbit S) univ = timeMass S q := by
  let π := digitMeasure (fun _ : ℕ => q)
  have mf : MeasurePreserving Prod.fst (freshBase q) π := ⟨measurable_fst,by
    rw [freshBase,Measure.map_fst_prod,measure_univ,one_smul]⟩
  have m0 := (measurePreserving_eval_infinitePi (fun _ : ℕ => q.toMeasure) 0).comp mf
  rw [Palm.occupation_mass (freshBase q) (measurable_sourceRoof S) (measurable_orbit S)]
  exact m0.lintegral_comp (measurable_of_finite (fun R => ENNReal.ofReal (roof S R)))

instance stationaryCoordinate_probability (q : PMF (Rule ι n)) : IsProbabilityMeasure (stationaryCoordinate S q) := by
  constructor
  rw [stationaryCoordinate,Measure.smul_apply,smul_eq_mul,original_occupation_mass,
    ENNReal.inv_mul_cancel (timeMass_ne_zero S q) (timeMass_ne_top S q)]

theorem coordinate_stationary (q : PMF (Rule ι n)) (t : ℝ) (ht : 0≤t) :
    MeasurePreserving (fun P : State S n => advance P t ht) (stationaryCoordinate S q) (stationaryCoordinate S q) := by
  have h := Palm.occupation_preserving (freshBase q) (signed_renew_preserving S q)
    (measurable_sourceRoof S) (fun x => (roof_pos S (x.1 0)).le) (measurable_orbit S)
    (orbit_return S) ht (measurable_advance t ht) (fun x _ hu => orbit_advance S x ht hu)
  refine ⟨h.measurable,?_⟩
  rw [stationaryCoordinate,Measure.map_smul,h.map_eq]
  exact h.measurable.aemeasurable

variable {k : ℕ} (C : Fin k → Coordinate n) (p : Weights C)
def stationaryPaths := Measure.pi (fun i => stationaryCoordinate (C i).sys (rawRuleLaw (p i) n))
instance : IsProbabilityMeasure (stationaryPaths C p) := by unfold stationaryPaths; infer_instance

theorem original_paths_stationary (t : ℝ) (ht : 0≤t) :
    MeasurePreserving (step C t ht) (stationaryPaths C p) (stationaryPaths C p) :=
  measurePreserving_pi _ _ (fun i => coordinate_stationary (C i).sys (rawRuleLaw (p i) n) t ht)

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.original_occupation_mass
#print axioms BanajiYu.Signed.RealClock.original_paths_stationary
