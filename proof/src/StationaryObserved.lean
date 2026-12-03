import PhaseBlocks
import StationaryUniform

/-! A large observed entropy on the original scalar law selects a physical
block length. The resulting mean component estimate uses the same law at every
starting level. Ergodicity is needed only on the selected physical block. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
def observation (P : Measure Ω) (ν : Ω → Measure ℝ) (rad : ℝ) (j : ℕ) := ∫ w,meshH (ν w) rad j ∂P
def upperRate (P : Measure Ω) (ν : Ω → Measure ℝ) (rad : ℝ) := limsup (fun j : ℕ => observation P ν rad j / j) atTop

variable {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]
    (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

theorem loss_from_observation {P : Measure Ω} [IsProbabilityMeasure P] (erg : ∀ N : ℕ,N ≠ 0 → Ergodic (T^[N]) P)
    {b M rad r s : ℝ} (hb : 0<b) (hlt : b<1) (hM : 0≤M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u w,|d u w| ≤ M) (reg : BlockRegular T d p b) (hrr : 0≤r) (hrs : r<s)
    (often : ∃ᶠ j : ℕ in atTop,s < observation P (law T d p b) rad j / j) :
    ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j : ℕ, (∫ w,loss (law T d p b w) rad (r*m) j m ∂P) ≤ (r*m)*ε := by
  have hrad := (div_nonneg hM (sub_pos.mpr hlt).le).trans hr
  obtain ⟨l,hl⟩ := observation_cut hb hlt hrad
  let K := ⌈rad+1⌉₊
  let L := ⌈rad⌉₊
  let C := Real.log 3 + Real.log (2*(K:ℝ)+1) + r*l
  have grow := (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hrs)).eventually_gt_atTop C
  obtain ⟨j,ho,hj,hbig⟩ := (often.and_eventually ((eventually_gt_atTop (0:ℕ)).and grow)).exists
  have hpos : 0<(j:ℝ) := by exact_mod_cast hj
  rw [lt_div_iff₀ hpos] at ho
  change C < j*(s-r) at hbig
  obtain ⟨N,hN,hscaled,hbottom⟩ := hl j hj
  let inst : NeZero N := ⟨hN⟩
  let β := b^N
  let g := blockD T d N b
  let q := blockP T p N
  have hb' : β<1 := pow_lt_one₀ hb.le hlt hN
  have hβ := pow_pos hb N
  have pos := sub_pos.mpr hb'
  have eqR : rad*(1-β)/(1-β) = rad := mul_div_cancel_right₀ _ pos.ne'
  have hd' (v : Ω) (z : Letters A (word T N v)) : |g v z| ≤ rad*(1-β) :=
    finite_block_bound N hb _ (fun i => (hd _ (z i)).trans ((div_le_iff₀ (sub_pos.mpr hlt)).mp hr))
  have obs := observe_block T d p N hb hlt hM hr hd reg.kernel (block_integrable reg N P) j hscaled
  change observation P (law T d p b) rad j ≤ (∫ w,binEntropy β (g w) (q w) ∂P)+Real.log 3 at obs
  have hsl : r*((j+l:ℕ):ℝ)+Real.log (2*(K:ℝ)+1) < ∫ w,binEntropy β (g w) (q w) ∂P := by
    dsimp [C] at hbig
    push_cast
    nlinarith
  have iden : law T d p b = law (T^[N]) g q β := funext (blocked_law T d p N hb hlt hd)
  have mn : MeasurableLaw (law (T^[N]) g q β) := iden ▸ reg.kernel
  obtain ⟨I,hi⟩ := reg.infoBound N
  rw [iden]
  exact uniform_loss (T^[N]) g q (erg N hN) hβ hb' (mul_nonneg hrad pos.le) eqR.le hd' hi mn
    (reg.entropy N) (block_integrable reg N P) (j+l) K L (by omega) hbottom
    (by rw [eqR]; exact Nat.le_ceil _) (by rw [eqR]; exact Nat.le_ceil _) hrr hsl

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.loss_from_observation
