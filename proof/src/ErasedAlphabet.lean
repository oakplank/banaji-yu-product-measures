import MarkTable
import BernoulliBlocks

/-! An erased payload has one letter of zero translation. A retained
payload keeps its full original letter alphabet and probabilities. -/
namespace BanajiYu.Signed.Mark
open MeasureTheory ProbabilityTheory Finset Prefix
open scoped ENNReal BigOperators
noncomputable section
variable {Y : Type*} [Fintype Y] {A : Y → Type*}
def Letter (A : Y → Type*) : Option Y → Type _
  | none => PUnit
  | some y => A y

instance [∀ y,Fintype (A y)] (z : Option Y) : Fintype (Letter A z) := by cases z <;> dsimp [Letter] <;> infer_instance
instance [∀ y,MeasurableSpace (A y)] (z : Option Y) : MeasurableSpace (Letter A z) := by cases z <;> dsimp [Letter] <;> infer_instance
instance [∀ y,MeasurableSpace (A y)] [∀ y,MeasurableSingletonClass (A y)] (z : Option Y) : MeasurableSingletonClass (Letter A z) := by
  cases z <;> first | infer_instance | exact ⟨fun _ => trivial⟩ | exact (inferInstance : MeasurableSingletonClass (A _))

def letterLaw (p : ∀ y,PMF (A y)) : (z : Option Y) → PMF (Letter A z)
  | none => PMF.pure PUnit.unit
  | some y => p y

def letterDigit (d : (y : Y) → A y → ℝ) : (z : Option Y) → Letter A z → ℝ
  | none => fun _ => 0
  | some y => d y

theorem entropy_erase [∀ y,Fintype (A y)] (π : PMF Y) (a : ℝ≥0∞) (ha : a ≤ 1) (p : ∀ y,PMF (A y)) :
    (∑ z : Option Y,(tagLaw π a ha z).toReal*nats (letterLaw p z)) =
      a.toReal*∑ y,(π y).toReal*nats (p y) := by
  rw [Fintype.sum_option]
  have erase : nats (letterLaw p none) = 0 := by
    change nats (PMF.pure PUnit.unit) = 0
    simp [nats,summand,tsum_fintype]
  rw [erase,mul_zero,zero_add,mul_sum]
  apply sum_congr rfl
  intro y _
  change (a*π y).toReal*nats (p y) = _
  rw [ENNReal.toReal_mul,mul_assoc]

end
end BanajiYu.Signed.Mark

#print axioms BanajiYu.Signed.Mark.entropy_erase
