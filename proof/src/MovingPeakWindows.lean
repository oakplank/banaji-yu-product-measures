import OriginalPhysicalPeaks
import DyadicPhysicalSchedule
import RealAdvance
import RealCutBound

/-! The actual large-Fourier-coefficient cover holds at every late
physical macro cut. Its size and width use the original raw tail. -/
namespace BanajiYu.Signed.Peaks
open Set Finset Filter MeasureTheory ProbabilityTheory Thin RealClock Bands
open scoped BigOperators Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {n : ℕ} {S : System ι} (P : State S n)

theorem cut_multiple {d : ℝ} (hd : 0≤d) (m : ℕ) :
    RealClock.cut P ((m:ℝ)*d)≤ m*capacity S n d := by
  induction m with
  | zero => simp only [Nat.cast_zero,zero_mul,RealClock.cut_zero,le_refl]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,cut_add P _ _ (mul_nonneg (Nat.cast_nonneg m) hd) hd,Nat.succ_mul]
    exact Nat.add_le_add ih (cut_le_capacity S n d _)

theorem cut_multiple_diverges {d : ℝ} (hd : 0<d) :
    Tendsto (fun m : ℕ => RealClock.cut P ((m:ℝ)*d)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  obtain ⟨N,hN⟩ := exists_nat_gt (RealClock.elapsed P r/d)
  filter_upwards [eventually_ge_atTop N] with m hm
  have e := ((div_lt_iff₀ hd).mp hN).le.trans (mul_le_mul_of_nonneg_right (show (N:ℝ)≤ m by exact_mod_cast hm) hd.le)
  by_contra! before
  have bad := (RealClock.elapsed_mono P).monotone (Nat.succ_le_of_lt before)
  have spec := (RealClock.cut_spec P ((m:ℝ)*d) (mul_nonneg (Nat.cast_nonneg m) hd.le)).2
  linarith [P.age_nonneg]

theorem moving_peak_windows (good : PhysicalPeaks S P.rule) {δ : ℝ} (hδ : 0<δ) :
    ∃ θ W : ℝ,0<θ ∧ 0<W ∧ ∀ D> (0:ℝ),∃ K : ℝ,0≤K ∧ ∀ d>(0:ℝ),∀ᶠ m : ℕ in atTop,
      ∃ F : Finset ℝ,(F.card:ℝ)≤K*(windowTop d m)^δ ∧ ∀ t : ℝ,|t|≤D*windowTop d m →
        (windowTop d m)^(-θ)<‖charFun (thinTail S P.rule (RealClock.cut P ((m:ℝ)*(8*d)))) t‖ →
        ∃ z∈F,|t-z|≤W := by
  obtain ⟨θ,W,ht,hw,all⟩ := good δ hδ
  refine ⟨θ,W,ht,hw,?_⟩
  intro D hD
  obtain ⟨K,hK,raw⟩ := all D hD
  refine ⟨K,hK,?_⟩
  intro d hd
  let a := (capacity S n (8*d):ℝ)/(5*d)
  have ap : 0≤a := by dsimp [a]; positivity
  have bound := (cut_multiple_diverges P (show 0<8*d by positivity)).eventually (raw a ap)
  filter_upwards [bound] with m step
  apply step (windowTop d m) (Real.one_le_exp_iff.mpr (by positivity))
  have cc : (RealClock.cut P ((m:ℝ)*(8*d)):ℝ)≤(m:ℝ)*capacity S n (8*d) := by exact_mod_cast cut_multiple P (show 0≤8*d by positivity) m
  exact cc.trans_eq (by rw [windowTop,Real.log_exp]; dsimp [a]; field_simp)
end
end BanajiYu.Signed.Peaks
#print axioms BanajiYu.Signed.Peaks.cut_multiple
#print axioms BanajiYu.Signed.Peaks.moving_peak_windows
