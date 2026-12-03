import ThinCommutator

/-! Independent fair exchanges of the thin words and independent uniform
redraws of the thick words restore the original joint word identities. -/
namespace BanajiYu.Signed.Thin
open Finset MeasureTheory ProbabilityTheory Prefix
open scoped ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι]

def oriented (u : Word ι 2) (b : Bool) := if b then flipWord u else u
def swapLaw (u : Word ι 2) := (PMF.uniformOfFintype Bool).map (oriented u)

theorem flip_weight (p : PMF ι) (u : Word ι 2) : iidWord p 2 (flipWord u)=iidWord p 2 u := by
  simp [iidWord,wordLaw_apply,Fin.prod_univ_succ,flipWord,mul_comm]

theorem reverse_law (p : PMF ι) : (iidWord p 2).map flipWord=iidWord p 2 := by
  classical
  ext w
  rw [PMF.map_apply]
  have eqn (u : Word ι 2) : (w=flipWord u) ↔ u=flipWord w := by
    constructor
    · rintro rfl
      exact (flip_involution u).symm
    · rintro rfl
      exact (flip_involution w).symm
  simp_rw [eqn]
  simp [flip_weight]

theorem swap_recovers (p : PMF ι) : (iidWord p 2).bind swapLaw=iidWord p 2 := by
  let m := PMF.uniformOfFintype Bool
  change ((iidWord p 2).bind fun u => m.bind fun b => PMF.pure (oriented u b))=_
  rw [PMF.bind_comm]
  have row (b : Bool) : ((iidWord p 2).bind fun u => PMF.pure (oriented u b))=iidWord p 2 := by
    cases b with
    | false => exact PMF.bind_pure _
    | true => exact reverse_law p
  simp only [row,PMF.bind_const]

theorem independent_redraw (p : PMF ι) (S : System ι) (q n : ℕ) :
    (rawRuleLaw p n).bind (fun R => (swapLaw R.thin).bind fun t =>
      (redraw S q R.thin R.thick).map (fun z => (t,z))) =
    (iidWord p 2).bind (fun t => (iidWord p n).map (fun z => (t,z))) := by
  have row (t : Word ι 2) :
      ((iidWord p n).bind fun r => (swapLaw t).bind fun s => (redraw S q t r).map (fun z => (s,z))) =
      (swapLaw t).bind (fun s => (iidWord p n).map (fun z => (s,z))) := by
    rw [PMF.bind_comm]
    simp_rw [← PMF.map_bind,redraw_recovers_iidWord]
  simp only [rawRuleLaw,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  simp_rw [row]
  rw [← PMF.bind_bind,swap_recovers]

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.swap_recovers
#print axioms BanajiYu.Signed.Thin.independent_redraw

