import RetainedDimension

/-! Countable limits recover the full entropy rate when the retention
probability increases to one and the fixed buffer cost vanishes. -/
namespace BanajiYu.Signed.Mask
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem lower_limit (P : Measure Ω) (ν : Ω → Measure ℝ) (r : ℕ → ℝ) (v : ℝ)
    (lim : Tendsto r atTop (𝓝 v)) (h : ∀ k,∀ᵐ ω ∂P,LowerBound (ν ω) (ENNReal.ofReal (min 1 (r k)))) :
    ∀ᵐ ω ∂P,LowerBound (ν ω) (ENNReal.ofReal (min 1 v)) := by
  have all := ae_all_iff.mpr h
  have tend : Tendsto (fun j => ENNReal.ofReal (min 1 (r j))) atTop (𝓝 (ENNReal.ofReal (min 1 v))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.min lim)
  filter_upwards [all] with ω hω
  intro E mE dim
  obtain ⟨j,hj⟩ := (tend.eventually (lt_mem_nhds dim)).exists
  exact hω j E mE hj

theorem exhaust_fraction (P : Measure Ω) (ν : Ω → Measure ℝ) (R g : ℝ) (hg : 0 < g) (p : ℕ) (hp : 0<p)
    (stage : ∀ a : ℝ,0≤a → a<1 → ∃ b : ℕ,∀ ℓ : ℕ,0<ℓ →
      ∀ᵐ ω ∂P,LowerBound (ν ω) (ENNReal.ofReal (min 1 (a*(((ℓ*p:ℕ):ℝ)*R)/(((b*p+ℓ*p:ℕ):ℝ)*g))))) :
    ∀ᵐ ω ∂P,LowerBound (ν ω) (ENNReal.ofReal (min 1 (R/g))) := by
  have hpr : (p:ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have fixA (a : ℝ) (ha : 0≤a) (hlt : a<1) : ∀ᵐ ω ∂P,LowerBound (ν ω) (ENNReal.ofReal (min 1 (a*R/g))) := by
    obtain ⟨b,hb⟩ := stage a ha hlt
    let f (j : ℕ) := a*((((j+1)*p:ℕ):ℝ)*R)/(((b*p+(j+1)*p:ℕ):ℝ)*g)
    have eqn (j : ℕ) : f j = (a*((p:ℝ)*R)+a*((p:ℝ)*R)*j)/((((b:ℝ)*p+p)*g)+((p:ℝ)*g)*j) := by
      unfold f
      push_cast
      congr 1 <;> ring
    have val : a*((p:ℝ)*R)/((p:ℝ)*g)=a*R/g := by field_simp [hpr,hg.ne']
    apply lower_limit P ν f _ _ (fun j => hb (j+1) (Nat.zero_lt_succ _))
    rw [← val]
    exact (tendsto_add_mul_div_add_mul_atTop_nhds (a*((p:ℝ)*R)) (((b:ℝ)*p+p)*g) (a*((p:ℝ)*R)) (mul_ne_zero hpr hg.ne')).congr (fun j => (eqn j).symm)
  let a (j : ℕ) := 1-1/((j:ℝ)+1)
  have lt1 (j) : a j < 1 := sub_lt_self 1 (one_div_pos.mpr (by positivity))
  have non (j) : 0 ≤ a j := sub_nonneg.mpr ((div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  have atOne : Tendsto a atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply lower_limit P ν (fun j => a j*R/g) _ _ (fun j => fixA (a j) (non j) (lt1 j))
  simpa only [one_mul] using (atOne.mul_const R).div_const g

end
end BanajiYu.Signed.Mask

#print axioms BanajiYu.Signed.Mask.lower_limit
#print axioms BanajiYu.Signed.Mask.exhaust_fraction
