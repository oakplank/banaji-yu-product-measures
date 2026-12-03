import CadenceAverages

/-! One common physical sampling time gives the same Birkhoff averages for
all positive sampled powers and all countably many prescribed tests. -/
namespace BanajiYu.Signed.Cadence
open Set Filter MeasureTheory MeasurableSpace
open scoped Topology MeasureTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] (F : Flow P)

theorem cadence_time : ∀ᵐ t ∂cadenceLaw,t ∈ Ioc (1:ℝ) 2 := ae_restrict_mem measurableSet_Ioc

theorem common_power_average {f : X → ℝ} (mf : Measurable f) (hf : ∀ x,|f x| ≤ 1)
    {m : ℕ} (hm : 0 < m) : ∀ᵐ t ∂cadenceLaw,∀ᵐ x ∂P,
      Tendsto (fun N : ℕ => birkhoffAverage ℝ ((F.act t)^[m]) f N x) atTop (𝓝 (P[f | invariants (F.act t)] x)) := by
  obtain ⟨v,hv,subseq⟩ := cadence_subsequence F mf hf hm
  have top : Tendsto (fun j => (v j)^2) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_self_pow (by decide : 2 ≠ 0) (v j)) hv.tendsto_atTop
  have ig : Integrable f P := Integrable.of_bound mf.aestronglyMeasurable 1 (Eventually.of_forall hf)
  filter_upwards [subseq,cadence_time] with t good time
  let T := F.act t
  let U := T^[m]
  let g := P[f | invariants U]
  have ht : 0 ≤ t := (zero_lt_one.trans time.1).le
  have mp := F.pres t ht
  have avg : ∀ᵐ x ∂P,Tendsto (fun N : ℕ => birkhoffAverage ℝ U f N x) atTop (𝓝 (g x)) :=
    FractalGeometry.Ergodic.birkhoff_ae (mp.iterate m) ig
  have fixed : ∀ᵐ x ∂P,g (T x)=g x := by
    filter_upwards [good,avg,mp.quasiMeasurePreserving.ae avg] with x hx h0 h1
    have lim := ((h0.sub h1).comp top).pow 2
    simp_rw [discrepancy_average F f ht] at hx
    have zero : (g x-g (T x))^2=0 := tendsto_nhds_unique lim hx
    nlinarith
  have eqn : g =ᵐ[P] P[f | invariants T] :=
    (condExp_fixed_of_ae mp g integrable_condExp fixed).symm.trans
      (condExp_condExp_of_le (le_invariants_iterate T m) (invariants_le U))
  filter_upwards [avg,eqn] with x hx he
  exact he ▸ hx

theorem common_cadence {J : Type*} [Countable J] (f : J → X → ℝ) (mf : ∀ j,Measurable (f j)) (hf : ∀ j x,|f j x| ≤ 1) :
    ∃ t ∈ Ioc (1:ℝ) 2,∀ j (m : ℕ),m ≠ 0 → ∀ᵐ x ∂P,
      Tendsto (fun N : ℕ => birkhoffAverage ℝ ((F.act t)^[m]) (f j) N x) atTop
        (𝓝 (P[f j | invariants (F.act t)] x)) := by
  have all (j : J) (m : ℕ) : ∀ᵐ t ∂cadenceLaw,m ≠ 0 → ∀ᵐ x ∂P,
      Tendsto (fun N : ℕ => birkhoffAverage ℝ ((F.act t)^[m]) (f j) N x) atTop
        (𝓝 (P[f j | invariants (F.act t)] x)) := by
    by_cases hm : m=0
    · exact Eventually.of_forall fun _ ne => (ne hm).elim
    · exact (common_power_average F (mf j) (hf j) (Nat.pos_of_ne_zero hm)).mono fun _ h _ => h
  exact (cadence_time.and (ae_all_iff.mpr fun j => ae_all_iff.mpr (all j))).exists

end
end BanajiYu.Signed.Cadence

#print axioms BanajiYu.Signed.Cadence.common_cadence
