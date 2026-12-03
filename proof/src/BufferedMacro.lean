import MarkedDriver

/-! Use a common stationary lower bound for the actual buffer to construct
iid observations of the whole following payload. The auxiliary seed sequence
is independent of the unmodified physical driver. -/
namespace BanajiYu.Signed.Mark
open Finset MeasureTheory ProbabilityTheory Trace Tick
open scoped ENNReal BigOperators
noncomputable section
variable {S W Y : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace W]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace (Option Y)] [MeasurableSingletonClass (Option Y)]

theorem bind_probability {T : Type*} [MeasurableSpace T] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (B : S → Measure T) [∀ s,IsProbabilityMeasure (B s)] : IsProbabilityMeasure (ρ.bind B) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_of_finite B).aemeasurable]
  simp

def observed (ρ : Measure S) [IsProbabilityMeasure ρ] (B : S → Measure (Y × S)) [∀ s,IsProbabilityMeasure (B s)] : PMF Y := by
  let inst := bind_probability ρ B
  let inst := (Measure.isProbabilityMeasure_map_iff (measurable_fst (α := Y) (β := S)).aemeasurable).mpr inst
  exact ((ρ.bind B).map Prod.fst).toPMF

omit [MeasurableSpace (Option Y)] [MeasurableSingletonClass (Option Y)] in
theorem buffer_payload_minorant (M : S → Measure S) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (B : S → Measure (Y × S)) [∀ s,IsProbabilityMeasure (B s)] (a : ℝ≥0∞) (lower : ∀ s,a • ρ ≤ M s)
    (s : S) (y : Y) :
    a*observed ρ B y ≤ payload (fun u => (M u).bind B) s y := by
  let E : Set (Y × S) := Prod.fst ⁻¹' {y}
  have mE : MeasurableSet E := (measurableSet_singleton y).preimage measurable_fst
  change a*((ρ.bind B).map Prod.fst {y}) ≤ ((M s).bind B) E
  rw [Measure.map_apply measurable_fst (measurableSet_singleton y)]
  change a*(ρ.bind B E) ≤ _
  simp only [Measure.bind_apply mE (measurable_of_finite B).aemeasurable]
  calc
    _ = ∫⁻ v,B v E ∂(a • ρ) := (lintegral_smul_measure _ _).symm
    _ ≤ _ := lintegral_mono' (lower s) (fun _ => le_rfl)

theorem buffered_iid_labels (P : Measure W) [IsProbabilityMeasure P]
    (buffer : S × W → S × W) (mb : Measurable buffer)
    (M : S → Measure S) [∀ s,IsProbabilityMeasure (M s)] (brow : ∀ s,P.map (fun w => buffer (s,w)) = (M s).prod P)
    (suffix : S × W → (Y × S) × W) (ms : Measurable suffix)
    (B : S → Measure (Y × S)) [∀ s,IsProbabilityMeasure (B s)] (srow : ∀ s,P.map (fun w => suffix (s,w)) = (B s).prod P)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (a : ℝ≥0∞) (ha : a ≤ 1) (lower : ∀ s,a • ρ ≤ M s) :
    let raw := suffix ∘ buffer
    let π := observed ρ B
    ∃ U : PMF (Table S Y),∀ s : S,
      (P.prod (future U)).map (fun wu => labels (emit raw) (s,wu)) = future (tagLaw π a ha) := by
  let D := fun s => (M s).bind B
  let inst (s : S) : IsProbabilityMeasure (D s) := bind_probability (M s) B
  let π := observed ρ B
  have minor := buffer_payload_minorant M ρ B a lower
  refine ⟨tables (chance D π a) (chance_le D π a minor),fun s => ?_⟩
  have full (x : S) : P.map (fun w => (suffix ∘ buffer) (x,w)) = (D x).prod P := by
    have mx : Measurable (fun w => buffer (x,w)) := mb.comp (measurable_const.prodMk measurable_id)
    calc
      _ = (P.map (fun w => buffer (x,w))).map suffix := (Measure.map_map ms mx).symm
      _ = _ := by rw [brow,lift_product (M x) P suffix ms B srow]
  exact original_iid_marks P (suffix ∘ buffer) (ms.comp mb) D full π a ha minor s

end
end BanajiYu.Signed.Mark

#print axioms BanajiYu.Signed.Mark.bind_probability
#print axioms BanajiYu.Signed.Mark.buffer_payload_minorant
#print axioms BanajiYu.Signed.Mark.buffered_iid_labels
