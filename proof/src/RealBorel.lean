import RealEntrance
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The actual rule stream, sign and legal physical age form a standard
Borel space, so its conditional laws are honest probability kernels. -/
namespace BanajiYu.Signed.RealClock
open Set MeasureTheory
noncomputable section

theorem standardBorel_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [h : StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  obtain ⟨t,bt,pt⟩ := h.polish
  let _tx : TopologicalSpace X := t.induced e
  have bx : BorelSpace X := ⟨by
    change ‹MeasurableSpace X› = @borel X (t.induced e)
    rw [borel_comap,← @BorelSpace.measurable_eq Y t _ bt,e.measurableEmbedding.comap_eq]⟩
  exact ⟨⟨_tx,bx,@Equiv.polishSpace_induced X Y t pt e.toEquiv⟩⟩

variable {ι : Type*} [Fintype ι] (S : System ι) {n : ℕ}

def entranceEquiv : State S n ≃ᵐ Palm.strip (sourceRoof (n := n) S) where
  toFun w := ⟨entrance S w,w.age_nonneg,w.inside⟩
  invFun z := ⟨z.val.1.1,z.val.2,z.prop.1,z.prop.2,z.val.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_entrance S).subtype_mk
  measurable_invFun := measurable_comap_iff.mpr
    (measurable_subtype_coe.fst.fst.prodMk (measurable_subtype_coe.snd.prodMk measurable_subtype_coe.fst.snd))

instance standardBorel_state : StandardBorelSpace (State S n) := by
  let := (Palm.measurable_strip (measurable_sourceRoof (n := n) S)).standardBorel
  exact standardBorel_equiv (entranceEquiv S)

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.standardBorel_state
