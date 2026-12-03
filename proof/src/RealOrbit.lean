import RealMeasurable

/-! Start at the boundary of an actual signed word. The orbit reaches the
next iid source stream with exactly its accumulated orientation. -/
namespace BanajiYu.Signed.RealClock
open Set MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι) {n : ℕ}

abbrev Marked (ι : Type*) (n : ℕ) := (ℕ → Rule ι n) × Bool
def start (x : Marked ι n) : State S n := ⟨x.1,0,le_rfl,roof_pos S _,x.2⟩
def sourceRoof (x : Marked ι n) := roof S (x.1 0)
def renew (x : Marked ι n) : Marked ι n := (fun j => x.1 (j+1),if slope S (x.1 0)<0 then !x.2 else x.2)
def orbit (z : Marked ι n × ℝ) := advance (start S z.1) (max z.2 0) (le_max_right ..)

omit [Fintype ι] in
theorem measurable_start : Measurable (start (n := n) S) := by
  apply measurable_comap_iff.mpr
  exact measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

theorem measurable_sourceRoof : Measurable (sourceRoof (n := n) S) :=
  (measurable_of_finite (roof S)).comp ((measurable_pi_apply 0).comp measurable_fst)

theorem measurable_advance_param {X : Type*} [MeasurableSpace X] {P : X → State S n} (mP : Measurable P)
    {t : X → ℝ} (mt : Measurable t) (ht : ∀ x,0≤t x) : Measurable fun x => advance (P x) (t x) (ht x) := by
  have mc : Measurable (fun x => cut (P x) (t x)) :=
    measurable_find (fun x => cut_exists (P x) ((P x).age+t x))
      (fun j => measurableSet_lt ((measurable_age.comp mP).add mt) ((measurable_elapsed (j+1)).comp mP))
  apply measurable_comap_iff.mpr
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    exact measurable_at_nat _ mc (fun a x => (P x).rule (a+j)) (fun a => (measurable_rule (a+j)).comp mP)
  · apply Measurable.prodMk
    · exact ((measurable_age.comp mP).add mt).sub (measurable_at_nat _ mc _ fun j => (measurable_elapsed j).comp mP)
    · have mw := measurable_at_nat _ mc (fun j x => weight (P x) j) (fun j => (measurable_weight j).comp mP)
      exact ((measurable_of_finite (fun b : Bool => !b)).comp (measurable_reflected.comp mP)).ite
        (measurableSet_lt mw measurable_const) (measurable_reflected.comp mP)

theorem measurable_orbit : Measurable (orbit (n := n) S) :=
  measurable_advance_param S ((measurable_start S).comp measurable_fst)
    (measurable_snd.max measurable_const) (fun _ => le_max_right ..)

theorem advance_return (x : Marked ι n) :
    advance (start S x) (sourceRoof S x) (roof_pos S _).le = start S (renew S x) := by
  let P := start S x
  have first : elapsed P 1=sourceRoof S x := by
    rw [show (1:ℕ)=0+1 from rfl,elapsed_succ,elapsed_zero,zero_add]
    rfl
  have c : cut P (sourceRoof S x)=1 := by
    apply cut_unique
    · change elapsed P 1≤0+sourceRoof S x
      rw [first,zero_add]
    · change 0+sourceRoof S x < elapsed P (1+1)
      rw [zero_add,elapsed_succ,first]
      linarith [roof_pos S (P.rule 1)]
  have w : weight P 1=slope S (x.1 0) := by
    rw [show (1:ℕ)=0+1 from rfl,weight_succ,weight_zero,one_mul]
    rfl
  apply state_ext
  · funext j
    change x.1 (cut P (sourceRoof S x)+j)=x.1 (j+1)
    rw [c,Nat.add_comm]
  · change 0+sourceRoof S x-elapsed P (cut P (sourceRoof S x))=0
    rw [c,first,zero_add,sub_self]
  · change (if (if weight P (cut P (sourceRoof S x))<0 then !x.2 else x.2) then (-1:ℝ) else 1)=_
    rw [c,w]
    rfl

theorem orbit_return (x : Marked ι n) (u : ℝ) (hu : 0≤u) :
    orbit S (x,u+sourceRoof S x) = orbit S (renew S x,u) := by
  have h := (roof_pos S (x.1 0)).le
  change 0≤sourceRoof S x at h
  rw [add_comm u (sourceRoof S x)]
  simp only [orbit,max_eq_left hu,max_eq_left (add_nonneg h hu)]
  rw [advance_add _ _ _ h hu,advance_return]

theorem orbit_advance (x : Marked ι n) {t u : ℝ} (ht : 0≤t) (hu : 0≤u) :
    advance (orbit S (x,u)) t ht = orbit S (x,u+t) := by
  simp only [orbit,max_eq_left hu,max_eq_left (add_nonneg hu ht)]
  exact (advance_add _ _ _ hu ht).symm

end
end BanajiYu.Signed.RealClock

#print axioms BanajiYu.Signed.RealClock.measurable_orbit
#print axioms BanajiYu.Signed.RealClock.orbit_return
#print axioms BanajiYu.Signed.RealClock.orbit_advance
