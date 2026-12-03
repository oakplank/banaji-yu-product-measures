import TickStationary
import SeriesCut
import PhysicalRenewal

/-! The state carries the entire iid future rule sequence. At a renewal
its head enters the finite clock and its tail supplies the new independent
future. Conditioning on a fresh positive tick recovers the iid rule path. -/
namespace BanajiYu.Signed.Tick
open Finset MeasureTheory ProbabilityTheory Prefix Components
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
abbrev future (Q : PMF R) := digitMeasure (fun _ : ℕ => Q)
abbrev World (R : Type*) := State R × (ℕ → R)

def split (w : ℕ → R) := (w 0,fun j : ℕ => w (j+1))
def path (z : World R) (j : ℕ) : R := Nat.casesOn j z.1.1 (fun i => z.2 i)

omit [Fintype R] [MeasurableSingletonClass R] in
private lemma msplit : Measurable (split (R := R)) :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (j+1))

theorem split_preserving (Q : PMF R) : MeasurePreserving (split (R := R)) (future Q) (Q.toMeasure.prod (future Q)) := by
  let F := fun (w : ℕ → R) (i : Fin 1) => w i
  let T := fun (w : ℕ → R) (j : ℕ) => w (j+1)
  let W := wordLaw (fun _ : Fin 1 => Q)
  let read := fun (w : Fin 1 → R) => w 0
  have mf : Measurable F := Measurable.of_eval fun i => measurable_pi_apply i.val
  have mt : Measurable T := Measurable.of_eval fun j => measurable_pi_apply (j+1)
  have mr : Measurable read := measurable_pi_apply _
  have cut := cut_joint (D := fun _ : ℕ => R) (fun _ => Q) 1
  change (future Q).map (fun w => (F w,T w)) = W.toMeasure.prod (future Q) at cut
  have sub : W.toMeasure.map read = Q.toMeasure := by
    rw [show W.toMeasure = (future Q).map F from (first_word_measure (fun _ : ℕ => Q) 1).symm,
      Measure.map_map mr mf]
    exact Measure.infinitePi_map_eval _ 0
  refine ⟨msplit,?_⟩
  calc
    (future Q).map split = ((future Q).map (fun w => (F w,T w))).map (Prod.map read id) := by
      rw [Measure.map_map (mr.prodMap measurable_id) (mf.prodMk mt)]; rfl
    _ = _ := by rw [cut,← Measure.map_prod_map W.toMeasure (future Q) mr measurable_id,sub,Measure.map_id]

def advance (L : R → ℕ) (flip : R → Bool) (z : World R) : World R :=
  if z.1.2.1+1 < L z.1.1 then ((z.1.1,z.1.2.1+1,z.1.2.2),z.2)
  else ((z.2 0,0,z.1.2.2 ^^ flip z.1.1),fun j => z.2 (j+1))

theorem measurable_advance (L : R → ℕ) (flip : R → Bool) : Measurable (advance L flip) := by
  let A := {x : State R | x.2.1+1 < L x.1}
  have mA : MeasurableSet A := (Set.to_countable A).measurableSet
  have left : Measurable (fun z : World R => (z.1.1,z.1.2.1+1,z.1.2.2)) :=
    (measurable_of_countable (fun x : State R => (x.1,x.2.1+1,x.2.2))).comp measurable_fst
  let draw := fun (v : State R × R) => (v.2,(0:ℕ),v.1.2.2 ^^ flip v.1.1)
  have right : Measurable (fun z : World R => (z.2 0,(0:ℕ),z.1.2.2 ^^ flip z.1.1)) :=
    (measurable_of_countable draw).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  exact (left.prodMk measurable_snd).ite (measurable_fst mA)
    (right.prodMk (Measurable.of_eval fun j => (measurable_pi_apply (j+1)).comp measurable_snd))

private lemma advance_row (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (x : State R) (E : Set (State R))
    (hE : MeasurableSet E) (F : Set (ℕ → R)) (hF : MeasurableSet F) :
    future Q ((fun w => advance L flip (x,w)) ⁻¹' (E ×ˢ F)) = step Q L flip x E * future Q F := by
  classical
  by_cases h : x.2.1+1 < L x.1
  · by_cases he : (x.1,x.2.1+1,x.2.2) ∈ E
    · have equal : (fun w => advance L flip (x,w)) ⁻¹' (E ×ˢ F) = F := by ext; simp [advance,h,he]
      simp [equal,step,h,Measure.dirac_apply' _ hE,he]
    · have equal : (fun w => advance L flip (x,w)) ⁻¹' (E ×ˢ F) = ∅ := by ext; simp [advance,h,he]
      simp [equal,step,h,Measure.dirac_apply' _ hE,he]
  · let g := fun t : R => (t,(0:ℕ),x.2.2 ^^ flip x.1)
    let B := g ⁻¹' E
    have mB : MeasurableSet B := (measurable_of_finite g) hE
    have equal : (fun w => advance L flip (x,w)) ⁻¹' (E ×ˢ F) = split ⁻¹' (B ×ˢ F) := by
      ext; simp [advance,h,split,g,B]
    rw [equal,(split_preserving Q).measure_preimage (mB.prod hF).nullMeasurableSet,Measure.prod_prod]
    congr 1
    rw [step,ite_eq_right h,Measure.finsetSum_apply,PMF.toMeasure_apply_fintype]
    apply sum_congr rfl
    intro t _
    by_cases mem : g t ∈ E <;> simp [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hE,B,g] at mem ⊢ <;> simp [mem]

theorem conditional_step (Q : PMF R) (L : R → ℕ) (flip : R → Bool) (x : State R) :
    (future Q).map (fun w => advance L flip (x,w)) = (step Q L flip x).prod (future Q) := by
  apply Measure.ext_prod
  intro E F hE hF
  have m : Measurable (fun w : ℕ → R => advance L flip (x,w)) :=
    (measurable_advance L flip).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply m (hE.prod hF),Measure.prod_prod]
  exact advance_row Q L flip x E hE F hF

theorem stationary_path (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) (flip : R → Bool) :
    MeasurePreserving (advance L flip) ((stationary Q L).prod (future Q)) ((stationary Q L).prod (future Q)) := by
  let inst := stationary_prob Q L positive
  have m := measurable_advance L flip
  refine ⟨m,Measure.ext_prod ?_⟩
  intro E F hE hF
  rw [Measure.map_apply m (hE.prod hF),Measure.prod_apply (m (hE.prod hF)),Measure.prod_prod]
  change (∫⁻ x, future Q ((fun w => advance L flip (x,w)) ⁻¹' (E ×ˢ F)) ∂stationary Q L) = _
  simp_rw [advance_row Q L flip _ E hE F hF]
  rw [lintegral_mul_const _ (measurable_of_countable _),← Measure.bind_apply hE (measurable_of_countable _).aemeasurable,
    stationary_step Q L positive flip]

/-- The whole rule sequence, including the currently occupied rule, has
the original iid law after conditioning on a fresh positive tick. -/
theorem fresh_rule_path (Q : PMF R) (L : R → ℕ) (positive : ∀ r,0 < L r) :
    let η := stationary Q L
    let B := fresh (Set.univ : Set R)
    ((((η.prod (future Q)).restrict (B ×ˢ Set.univ)).map path)) = η B • future Q := by
  let η := stationary Q L
  let B := fresh (Set.univ : Set R)
  let inst := stationary_prob Q L positive
  have marginal : (η.restrict B).map Prod.fst = η B • Q.toMeasure := by
    ext E hE
    have equal : (Prod.fst : State R → R) ⁻¹' E ∩ B = fresh E := by ext; simp [B,fresh]
    rw [Measure.map_apply measurable_fst hE,Measure.restrict_apply (measurable_fst hE),equal,Measure.smul_apply,smul_eq_mul]
    exact stationary_fresh Q L positive E
  let cons : R × (ℕ → R) → ℕ → R := fun (z : R × (ℕ → R)) (n : ℕ) => Nat.casesOn n z.1 z.2
  have mc : Measurable cons := Measurable.of_eval fun n => by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  have inv : cons ∘ split = (id : (ℕ → R) → (ℕ → R)) := by
    funext w n
    cases n <;> rfl
  have back : (Q.toMeasure.prod (future Q)).map cons = future Q := by
    rw [← (split_preserving Q).map_eq,Measure.map_map mc msplit,inv,Measure.map_id]
  have first : Measurable (Prod.fst : State R → R) := measurable_fst
  calc
    (((η.prod (future Q)).restrict (B ×ˢ Set.univ)).map path) =
        (((η.restrict B).prod (future Q)).map (Prod.map Prod.fst id)).map cons := by
      rw [Measure.map_map (by exact mc) (first.prodMap measurable_id),← Measure.prod_restrict,Measure.restrict_univ]
      rfl
    _ = _ := by
      rw [← Measure.map_prod_map (η.restrict B) (future Q) first measurable_id,Measure.map_id,marginal,
        Measure.prod_smul_left,Measure.map_smul,back]
      exact mc.aemeasurable

end
end BanajiYu.Signed.Tick

#print axioms BanajiYu.Signed.Tick.split_preserving
#print axioms BanajiYu.Signed.Tick.measurable_advance
#print axioms BanajiYu.Signed.Tick.stationary_path
#print axioms BanajiYu.Signed.Tick.fresh_rule_path
#print axioms BanajiYu.Signed.Tick.conditional_step
