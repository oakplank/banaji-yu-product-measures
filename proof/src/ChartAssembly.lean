import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic

/-! Return from chart-dependent disintegrations to one physical input measure.
The same input may be represented by a different mixture in every chart. -/

open MeasureTheory Set
open scoped ENNReal

namespace BanajiYu.Chart

private theorem null_on_cover {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (region target : Set X) (pieces : ℕ → Set X)
    (cover : ∀ᵐ x ∂μ, x ∈ region → ∃ j, x ∈ pieces j)
    (nulls : ∀ j, μ (target ∩ pieces j) = 0) : μ (target ∩ region) = 0 := by
  have exceptional : μ {x | ¬(x ∈ region → ∃ j, x ∈ pieces j)} = 0 := cover
  apply measure_mono_null _ (measure_union_null (measure_iUnion_null nulls) exceptional)
  rintro x ⟨hx, hr⟩
  by_cases hp : ∃ j, x ∈ pieces j
  · obtain ⟨j, hj⟩ := hp
    exact Or.inl (mem_iUnion.mpr ⟨j, hx, hj⟩)
  · exact Or.inr (fun h => hp (h hr))

/-- Assume that each chart uses a genuine mixture representation of μ.
Almost every conditional input in the chart is covered by countably many
cylinders whose output restrictions are absolutely continuous. Then the full
pushforward is absolutely continuous. Overlapping charts and dependent
coordinates inside each conditional law are allowed. -/
theorem map_ac_of_chart_disintegrations {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (G : X → Y) (hG : Measurable G)
    (chart : ℕ → Set X) (hchart : ∀ j, MeasurableSet (chart j))
    (hfull : ∀ᵐ x ∂μ, ∃ j, x ∈ chart j)
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (base : (j : ℕ) → Measure (Ω j)) (law : (j : ℕ) → Ω j → Measure X)
    (hkernel : ∀ j, AEMeasurable (law j) (base j))
    (reconstruct : ∀ j, μ = (base j).bind (law j))
    (cyl : (j : ℕ) → Ω j → ℕ → Set X)
    (hcover : ∀ j, ∀ᵐ ω ∂base j, ∀ᵐ x ∂law j ω, x ∈ chart j → ∃ l, x ∈ cyl j ω l)
    (hac : ∀ j, ∀ᵐ ω ∂base j, ∀ l, ((law j ω).restrict (cyl j ω l)).map G ≪ ν) :
    μ.map G ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_
  rw [Measure.map_apply hG hs]
  let target := G ⁻¹' s
  have ht : MeasurableSet target := hG hs
  have localNull (j : ℕ) : μ (target ∩ chart j) = 0 := by
    rw [reconstruct j, Measure.bind_apply (ht.inter (hchart j)) (hkernel j)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hcover j, hac j] with ω hc ha
    apply null_on_cover _ _ _ _ hc
    intro l
    have h := ha l hnull
    rwa [Measure.map_apply hG hs, Measure.restrict_apply ht] at h
  simpa only [inter_univ] using null_on_cover μ univ target chart
    (hfull.mono (fun _ h _ => h)) localNull

end BanajiYu.Chart

#print axioms BanajiYu.Chart.map_ac_of_chart_disintegrations
