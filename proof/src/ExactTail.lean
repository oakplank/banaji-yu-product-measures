import DyadicComponents

/-! Strict ordinary-component hypothesis at offset zero, with the inclusive
level convention of the one-dimensional entropy growth theorem. -/
namespace BanajiYu.Components
open Finset MeasureTheory Prefix TailMass Filter
open scoped ENNReal BigOperators Topology
noncomputable section

def lowLevel (ν : Measure ℝ) (ε : ℝ) (m j : ℕ) : ℝ :=
  ν.real {x | dyadicBits (conditional ν j (bin (mesh j) x)) (j+m) / m < 1-ε}

lemma upper_complement (ν : Measure ℝ) [IsProbabilityMeasure ν] (rad ε : ℝ)
    (hs : ∀ᵐ x ∂ν, |x| ≤ rad) (j m : ℕ) (hm : 0 < m) :
    upperMass ν rad ((1-ε)*Real.log 2*m) j m = 1-lowLevel ν ε m j := by
  let P := fun z => dyadicBits (conditional ν j z) (j+m)/m < 1-ε
  let E := {x | P (bin (mesh j) x)}
  have mE : MeasurableSet E := ((Set.to_countable {z | P z}).measurableSet).preimage
    ((measurable_id.div_const (mesh j)).floor)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have eq : {x | (1-ε)*Real.log 2*m ≤ dyadicBits (conditional ν j (bin (mesh j) x)) (j+m)*Real.log 2} = Eᶜ := by
    ext x
    change _ ↔ ¬ (dyadicBits (conditional ν j (bin (mesh j) x)) (j+m)/m < 1-ε)
    rw [not_lt,le_div_iff₀ hmp]
    change (1-ε)*Real.log 2*m ≤ _ ↔ _
    rw [show (1-ε)*Real.log 2*m = ((1-ε)*m)*Real.log 2 by ring]
    exact mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))
  rw [upper_eq_conditional ν rad _ hs,eq,probReal_compl_eq_one_sub mE]
  rfl

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {A : R → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]

/-- For all sufficiently large component widths and then long level intervals,
all except an arbitrarily small probability of rule paths satisfy the strict
low-entropy test on the normalized restrictions of their infinite Borel law. -/
theorem actual_tail_test (Q : PMF R) (d : (u : R) → A u → ℝ) (p : (u : R) → PMF (A u))
    {b M rad ε : ℝ} (hb : 0 < b) (hlt : b < 1) (hM : 0 ≤ M) (hr : M/(1-b) ≤ rad)
    (hd : ∀ u x, |d u x| ≤ M) (hsub : rate Q b d p rad < (1-ε)*Real.log 2)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop,
      (digitMeasure (fun _ : ℕ => Q)).real
        {ω | (∑ j ∈ range (n+1), lowLevel (ruleLaw b d p ω) ε m j)/((n:ℝ)+1) ≤ 1-η} < δ := by
  let u := (1-ε)*Real.log 2
  obtain ⟨m₀,h⟩ := random_tail_components Q d p hb hlt hM hr hd hsub η δ hη hδ
  refine ⟨m₀+1,?_⟩
  intro m hm
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h m (by omega))
  filter_upwards [eventually_ge_atTop k] with n hn
  have main := hk (n+1) (by omega)
  apply (measureReal_mono (s₂ := {ω | η ≤ (∑ j ∈ range (n+1),
    upperMass (ruleLaw b d p ω) rad (u*m) j m)/((n+1:ℕ):ℝ)}) ?_).trans_lt main
  intro ω hw
  let ν := ruleLaw b d p ω
  let inst := rule_prob b d p ω
  have comp (j : ℕ) : upperMass ν rad (u*m) j m = 1-lowLevel ν ε m j :=
    upper_complement _ rad ε (rule_bounded hb hlt hM hr d p hd ω) j m (by omega)
  change (∑ j ∈ range (n+1), lowLevel ν ε m j)/((n:ℝ)+1) ≤ 1-η at hw
  change η ≤ (∑ j ∈ range (n+1),upperMass ν rad (u*m) j m)/((n+1:ℕ):ℝ)
  simp only [comp,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  have hn' : 0 < (n:ℝ)+1 := by positivity
  rw [div_le_iff₀ hn'] at hw
  rw [le_div_iff₀ hn']
  linarith

end
end BanajiYu.Components

#print axioms BanajiYu.Components.actual_tail_test
