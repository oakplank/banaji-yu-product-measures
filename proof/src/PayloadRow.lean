import DigitPushforward
import ErasedAlphabet

/-! Select the suffix of one real clock block. The probability is its true
product marginal and the discarded prefix adds one fixed displacement to
the deterministic comparison section. -/
namespace BanajiYu.Signed.Mask
open Finset Prefix MeasureTheory ProbabilityTheory Mark
open scoped ENNReal BigOperators
noncomputable section
variable {S Y : Type*} {A : S → Type*} [∀ s,Fintype (A s)] [∀ s,MeasurableSpace (A s)]
    [∀ s,MeasurableSingletonClass (A s)] (p : ∀ s,PMF (A s)) (d : (s : S) → A s → ℝ)
    (β : ℝ) {B H : ℕ}

abbrev RowWord (A : S → Type*) {n : ℕ} (s : Fin n → S) := (i : Fin n) → A (s i)
def rowLaw {n : ℕ} (s : Fin n → S) := wordLaw (fun i => p (s i))
def rowDigit {n : ℕ} (s : Fin n → S) (w : RowWord A s) := ∑ i,β^i.val*d (s i) (w i)
def trimmed (B : ℕ) {n : ℕ} (keep : Bool) (s : Fin n → S) (w : RowWord A s) :=
  ∑ i,if keep = true ∧ B ≤ i.val then β^i.val*d (s i) (w i) else 0

abbrev suffix (B : ℕ) {H : ℕ} (s : Fin (B+H) → S) := fun i : Fin H => s (Fin.natAdd B i)
abbrev select (B : ℕ) {H : ℕ} {s : Fin (B+H) → S} (w : RowWord A s) : RowWord A (suffix B s) := fun i => w (Fin.natAdd B i)

theorem suffix_law (s : Fin (B+H) → S) :
    (rowLaw p s).toMeasure.map (select B (s := s)) = (rowLaw p (suffix B s)).toMeasure := by
  unfold rowLaw
  rw [product_word,product_word]
  exact product_subsequence _ (Fin.natAdd B) (Fin.natAdd_injective H B)

omit [∀ s,Fintype (A s)] [∀ s,MeasurableSpace (A s)] [∀ s,MeasurableSingletonClass (A s)] in
theorem suffix_value (s : Fin (B+H) → S) (w : RowWord A s) :
    trimmed d β B true s w = β^B*rowDigit d β (suffix B s) (select B w) := by
  unfold trimmed rowDigit
  rw [Fin.sum_univ_add,mul_sum]
  simp only [Fin.val_castAdd,Fin.val_natAdd,not_le.mpr (Fin.isLt _),and_false,ite_false,sum_const_zero,zero_add,
    Nat.le_add_right,true_and,ite_true,pow_add,mul_assoc]

omit [∀ s,Fintype (A s)] [∀ s,MeasurableSpace (A s)] [∀ s,MeasurableSingletonClass (A s)] in
theorem extend_value (s : Fin (B+H) → S) (left : RowWord A (fun i : Fin B => s (Fin.castAdd H i)))
    (w : RowWord A (suffix B s)) :
    rowDigit d β s (Fin.addCases left w) =
      β^B*rowDigit d β (suffix B s) w+rowDigit d β (fun i : Fin B => s (Fin.castAdd H i)) left := by
  unfold rowDigit
  rw [Fin.sum_univ_add,mul_sum,add_comm]
  simp only [Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_assoc]

structure RowCoding {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) (full part : X → ℝ) (observed : Z → ℝ) where
  project : X → Z
  restore : Z → X
  constant : ℝ
  restore_inj : Function.Injective restore
  marginal : μ.map project = ν
  selected : ∀ w,part w = observed (project w)
  fill : ∀ w,full (restore w) = observed w+constant

def physical_row (s : Fin (B+H) → S) (t : Y → Fin H → S) (z : Option Y)
    (same : ∀ y,z=some y → suffix B s = t y) (ref : RowWord A s) :
    RowCoding (rowLaw p s).toMeasure (letterLaw (fun y => rowLaw p (t y)) z).toMeasure
      (rowDigit d β s) (trimmed d β B z.isSome s) (letterDigit (fun y w => β^B*rowDigit d β (t y) w) z) := by
  cases z with
  | none =>
    change RowCoding (rowLaw p s).toMeasure (PMF.pure (PUnit.unit : PUnit)).toMeasure _ (trimmed d β B false s) (fun _ : PUnit => 0)
    refine ⟨fun _ => PUnit.unit,fun _ => ref,rowDigit d β s ref,fun _ _ _ => Subsingleton.elim _ _,?_,?_,?_⟩
    · rw [Measure.map_const]
      simp [PMF.toMeasure_pure]
    · intro w
      simp [trimmed]
    · intro w
      simp
  | some y =>
    change RowCoding (rowLaw p s).toMeasure (rowLaw p (t y)).toMeasure _ (trimmed d β B true s)
      (fun w => β^B*rowDigit d β (t y) w)
    rw [← same y rfl]
    let left (i : Fin B) := ref (Fin.castAdd H i)
    refine ⟨select B,(fun v i => Fin.addCases (motive := fun k => A (s k)) left v i),rowDigit d β (fun i : Fin B => s (Fin.castAdd H i)) left,?_,suffix_law p s,suffix_value d β s,extend_value d β s left⟩
    intro u v h
    funext i
    simpa only [Fin.addCases_right] using congrFun h (Fin.natAdd B i)

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.suffix_law
#print axioms BanajiYu.Signed.Mask.suffix_value
#print axioms BanajiYu.Signed.Mask.extend_value
#print axioms BanajiYu.Signed.Mask.physical_row
