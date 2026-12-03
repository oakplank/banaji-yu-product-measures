import RaggedProduct
import OriginalCoupledRows
import RealReindex

/-! Each actual table column is used once in the retirement row of its
coordinate. This identifies the full product law of the sampled picks. -/
namespace BanajiYu.Signed.RealClock
open Set Finset MeasureTheory ProbabilityTheory Prefix Coding Components
open scoped BigOperators
noncomputable section
variable {k n : ℕ} (C : Fin k → Coordinate n) (τ : ℝ) (hτ : 0≤τ) (P : Paths C)

abbrev Tables := (i : Fin k) → ℕ → Table (C i).sys (C i).q n
abbrev allTablesLaw := Measure.pi (fun i => seeds (fun R : Rule (Fin (C i).size) n => choiceLaw (C i).sys (C i).q R))
abbrev Row := (_j : ℕ) × Fin k
abbrev RowSlots (j : Row (k := k)) := Fin (shapeAt C τ hτ P j.1 j.2).1.val

def tableIndex (p : (j : Row (k := k)) × RowSlots C τ hτ P j) : (_i : Fin k) × ℕ :=
  ⟨p.1.2,cuts C P τ p.1.2 p.1.1+p.2.val⟩

theorem tableIndex_injective : Function.Injective (tableIndex C τ hτ P) := by
  rintro ⟨⟨t,i⟩,a⟩ ⟨⟨u,l⟩,b⟩ same
  have coord : i=l := congrArg Sigma.fst same
  subst l
  have pos : cuts C P τ i t+a.val=cuts C P τ i u+b.val :=
    congrArg (fun p : (_i : Fin k) × ℕ => p.2) same
  have ha := a.isLt
  have hb := b.isLt
  change a.val < (shapeAt C τ hτ P t i).1.val at ha
  change b.val < (shapeAt C τ hτ P u i).1.val at hb
  have ha' := ha.trans_eq (count_at C τ hτ P t i)
  have hb' := hb.trans_eq (count_at C τ hτ P u i)
  have eqn : t=u := by
    rcases lt_trichotomy t u with lt|eqn|gt
    · have h := cuts_mono C P τ hτ i (show t+1≤u by omega)
      omega
    · exact eqn
    · have h := cuts_mono C P τ hτ i (show u+1≤t by omega)
      omega
  subst u
  have ab : a=b := Fin.ext (by omega)
  subst b
  rfl

def tablePicks (Z : Tables C) (j : ℕ) : Picks C τ (shapeAt C τ hτ P j) := fun i a =>
  Z i (cuts C P τ i j+a.val) (lookup C τ (shapeAt C τ hτ P j) i a)

theorem tablePicks_law : MeasurePreserving (tablePicks C τ hτ P) (allTablesLaw C)
    (digitMeasure (fun j => shapeLaw C τ (shapeAt C τ hτ P j))) := by
  let J := Row (k := k)
  let B := RowSlots C τ hτ P
  let e := tableIndex C τ hτ P
  let T := fun i : Fin k => Table (C i).sys (C i).q n
  let m := fun (i : Fin k) (_r : ℕ) => (tableLaw (C i).sys (C i).q n).toMeasure
  let R := fun (j : J) (a : B j) => lookup C τ (shapeAt C τ hτ P j.1) j.2 a
  let Y := fun (j : J) (a : B j) => Choice (C j.2).sys (C j.2).q (R j a)
  let ν := fun (j : J) (a : B j) => (choiceLaw (C j.2).sys (C j.2).q (R j a)).toMeasure
  let g := fun (j : J) (a : B j) (t : T j.2) => t (R j a)
  have each (j : J) (a : B j) : MeasurePreserving (g j a) (m j.2 (e ⟨j,a⟩).2) (ν j a) := by
    refine ⟨measurable_pi_apply _,?_⟩
    change ((tableLaw _ _ _).toMeasure.map (fun z => z (R j a)))=_
    rw [show (tableLaw (C j.2).sys (C j.2).q n).toMeasure=Measure.infinitePi (fun v : Rule (Fin (C j.2).size) n =>
      (choiceLaw (C j.2).sys (C j.2).q v).toMeasure) from Mask.product_word _,Measure.infinitePi_map_eval]
  have pack := regroup_tables (X := fun i (_r : ℕ) => T i) (Y := Y) m ν e
    (tableIndex_injective C τ hτ P) g each
  let Z := fun (t : ℕ) (i : Fin k) => (a : B ⟨t,i⟩) → Y ⟨t,i⟩ a
  let law := fun (t : ℕ) (i : Fin k) => Measure.infinitePi (ν ⟨t,i⟩)
  have curry : MeasurePreserving (MeasurableEquiv.piCurry Z) _ _ :=
    ⟨(MeasurableEquiv.piCurry Z).measurable,Measure.infinitePi_map_piCurry law⟩
  have actual := curry.comp pack
  have eqn (t : ℕ) : (shapeLaw C τ (shapeAt C τ hτ P t)).toMeasure=Measure.infinitePi (law t) := by
    rw [shapeLaw,Mask.product_word]
    apply congrArg Measure.infinitePi
    funext i
    exact Mask.product_word _
  unfold allTablesLaw digitMeasure
  rw [← Measure.infinitePi_eq_pi]
  simp_rw [eqn]
  exact actual

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.tableIndex_injective
#print axioms BanajiYu.Signed.RealClock.tablePicks_law
