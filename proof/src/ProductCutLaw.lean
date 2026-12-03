import PrivateCutLaw
import IndependentFamilies

/-! Private prefix vectors are independent of all remaining original
coordinate tails. The map permits several different address vectors
to give the same realized position. -/
namespace BanajiYu.Signed.Coding
open Set Finset MeasureTheory ProbabilityTheory Components Prefix RealClock Thin
open scoped ENNReal BigOperators
noncomputable section
local instance {J : Type*} {m : ℕ} : DecidableEq (Rule J m) := Classical.decEq _
variable {k n : ℕ} (C : Fin k → RealClock.Coordinate n)
abbrev PrefixLetters (i : Fin k) := Private (C i).sys (C i).q n
abbrev PrefixAt (m : Fin k → ℕ) (i : Fin k) := Word (PrefixLetters C i) (m i)
abbrev WeightsAt (m : Fin k → ℕ) (i : Fin k) := iidWord (auxiliary (C i).sys (C i).q n) (m i)
abbrev PrefixLaw (m : Fin k → ℕ) := Measure.pi (fun i => (WeightsAt C m i).toMeasure)
abbrev shiftedStreams (r : Streams C) (m : Fin k → ℕ) : Streams C := fun i j => r i (j+m i)

def placeAddress (r : Streams C) (m : Fin k → ℕ) (v : (i : Fin k) → PrefixAt C m i) (x : Fin k → ℝ) (i : Fin k) :=
  (addressMap (C i).sys (C i).q n (r i) (m i) (v i)).eval (x i)

theorem product_prefix_sample (G : ∀ i,SwapGeometry (C i).sys n) (r : Streams C) (m : Fin k → ℕ) :
    MeasurePreserving (fun z : ((i : Fin k) → PrefixAt C m i) × (Fin k → ℝ) => placeAddress C r m z.1 z.2)
      ((PrefixLaw C m).prod (inputProducts C (shiftedStreams C r m))) (inputProducts C r) := by
  let p := fun i => (WeightsAt C m i).toMeasure
  let q := fun i => conditional (C i).sys (C i).q n ((shiftedStreams C r m) i)
  have both := pair_families p q
  exact (apply_family _ _ _ (fun i => prefix_sample (C i).sys (C i).q n (G i) (r i) (m i))).comp both

theorem product_prefix_mixture (G : ∀ i,SwapGeometry (C i).sys n) (r : Streams C) (m : Fin k → ℕ) :
    inputProducts C r=∑ v : (i : Fin k) → PrefixAt C m i,(PrefixLaw C m) {v} •
      (inputProducts C (shiftedStreams C r m)).map (placeAddress C r m v) := by
  let h := product_prefix_sample C G r m
  ext B mB
  rw [← h.map_eq,Measure.map_apply h.measurable mB,Measure.prod_apply (h.measurable mB),
    lintegral_fintype,Measure.finsetSum_apply]
  apply sum_congr rfl
  intro v _
  have mm : Measurable (placeAddress C r m v) := h.measurable.comp
    (show Measurable (fun x : Fin k → ℝ => (v,x)) from measurable_const.prodMk measurable_id)
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply mm mB,mul_comm]
  rfl

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.product_prefix_sample
#print axioms BanajiYu.Signed.Coding.product_prefix_mixture
