import StationaryHigh
import ShiftTailGain

/-! The line convolution theorem now applies to individual conditional tails
of a stationary phase system. The exceptional set may change with the
observation scale. Every deterministic shift has the same probability. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass Set
open scoped ENNReal Topology BigOperators MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Ω → Measure ℝ) (mn : MeasurableLaw ν) (prob : ∀ w,IsProbabilityMeasure (ν w))
    {rad : ℝ} (env : ∀ w,∀ᵐ x ∂(ν w),|x| ≤ rad)
    (low : LowerWindows P ν rad)
include mn prob env low

theorem strict_test {ε : ℝ} (hsub : upperRate P ν rad < (1-ε)*Real.log 2)
    (η δ : ℝ) (hη : 0<η) (hδ : 0<δ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop,
    P.real {w | (∑ j ∈ range (n+1),lowLevel (ν w) ε m j)/((n:ℝ)+1) ≤ 1-η} < δ := by
  let u := (1-ε)*Real.log 2
  obtain ⟨m₀,h⟩ := random_components ν mn prob env low hsub η δ hη hδ
  refine ⟨m₀+1,?_⟩
  intro m hm
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h m (by omega))
  filter_upwards [eventually_ge_atTop k] with n hn
  have main := hk (n+1) (by omega)
  apply (measureReal_mono (s₂ := {ω | η ≤ (∑ j ∈ range (n+1),
    upperMass (ν ω) rad (u*m) j m)/((n+1:ℕ):ℝ)}) ?_).trans_lt main
  intro ω hw
  let θ := ν ω
  let inst := prob ω
  have comp (j : ℕ) : upperMass θ rad (u*m) j m = 1-lowLevel θ ε m j :=
    upper_complement _ rad ε (env ω) j m (by omega)
  change (∑ j ∈ range (n+1), lowLevel θ ε m j)/((n:ℝ)+1) ≤ 1-η at hw
  change η ≤ (∑ j ∈ range (n+1),upperMass θ rad (u*m) j m)/((n+1:ℕ):ℝ)
  simp only [comp,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  have hn' : 0 < (n:ℝ)+1 := by positivity
  rw [div_le_iff₀ hn'] at hw
  rw [le_div_iff₀ hn']
  linarith

theorem tail_gain {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) (hdiam : 2*rad ≤ ε⁻¹)
    (hsub : upperRate P ν rad < (1-ε)*Real.log 2) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ γ > 0, ∀ᶠ n : ℕ in atTop,P.real {w | ¬ gainsAt (ν w) n ε γ} < ρ := by
  obtain ⟨η₀,h₀,inv⟩ := FractalGeometry.Hochman.entropyGrowth_of_offset ε hε hε1
  let η := η₀/2
  have hη : 0 < η := half_pos h₀
  obtain ⟨m₀,good⟩ := strict_test ν mn prob env low hsub η ρ hη hρ
  let m := max 1 m₀
  obtain ⟨γ,hγ,N,gain⟩ := inv m (le_max_left ..) η hη (half_lt_self h₀)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [eventually_ge_atTop N,good m (le_max_right ..)] with n hn hg
  refine (measureReal_mono (s₂ := {ω | (∑ j ∈ range (n+1),
    lowLevel (ν ω) ε m j)/((n:ℝ)+1) ≤ 1-η}) ?_).trans_lt hg
  intro ω hbad
  by_contra he
  let θ := ν ω
  have hlow : 1-η < FractalGeometry.SelfConformal.levelProb θ 0 n (fun j x =>
      FractalGeometry.SelfConformal.dyadicEntropy (FractalGeometry.SelfConformal.component θ j x)
        (j+m)/m < 1-ε) := by
    rw [level_probability_vocabulary]
    exact lt_of_not_ge he
  have inst := prob ω
  have hae : ∀ᵐ x ∂θ, x ∈ Icc (-rad) (-rad+ε⁻¹) := (env ω).mono
    (fun x hx => ⟨(abs_le.mp hx).1,(abs_le.mp hx).2.trans (by linarith)⟩)
  have support : θ (Icc (-rad) (-rad+ε⁻¹))ᶜ = 0 := ae_iff.mp hae
  apply hbad
  intro ξ hξ hs hinfo
  rcases hs with ⟨a,ha⟩
  have input := gain n hn 0 ξ θ hξ inst ⟨a,by simpa only [pow_zero,div_one] using ha⟩
    ⟨-rad,by simpa only [pow_zero,div_one] using support⟩
    (by simpa only [zero_add,← bits_vocabulary] using hinfo) hlow
  simpa only [zero_add,← bits_vocabulary] using input

theorem shifted_gain {T : Ω → Ω} (stat : MeasurePreserving T P P)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) (hdiam : 2*rad ≤ ε⁻¹)
    (hsub : upperRate P ν rad < (1-ε)*Real.log 2) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ γ > 0,∀ᶠ m : ℕ in atTop,∃ E : Set Ω,MeasurableSet E ∧
      ∀ l : ℕ,P.real ((T^[l]) ⁻¹' E) < ρ ∧ ∀ w ∉ (T^[l]) ⁻¹' E,gainsAt (ν (T^[l] w)) m ε γ := by
  obtain ⟨γ,hγ,h⟩ := tail_gain ν mn prob env low hε hε1 hdiam hsub ρ hρ
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h] with m hm
  let bad := {w | ¬ gainsAt (ν w) m ε γ}
  let E := toMeasurable P bad
  have mE : MeasurableSet E := measurableSet_toMeasurable ..
  refine ⟨E,mE,?_⟩
  intro l
  constructor
  · have eqn : P ((T^[l]) ⁻¹' E) = P E := (stat.iterate l).measure_preimage mE.nullMeasurableSet
    change (P ((T^[l]) ⁻¹' E)).toReal < ρ
    rw [eqn,show P E = P bad from measure_toMeasurable bad]
    exact hm
  · intro w hw
    by_contra hn
    exact hw (subset_toMeasurable P bad hn)

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.tail_gain
#print axioms BanajiYu.Stationary.shifted_gain
