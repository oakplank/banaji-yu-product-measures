import PrefixEntropy
import StoppingScale

/-! Fine entropy at the SSS stopping depth. An entropy limit of a spatial
measure is a conclusion here. The inputs are a word gap and digit statistics. -/

open Filter Finset
open scoped Topology BigOperators

namespace BanajiYu.Prefix

noncomputable section
variable {A : ℕ → Type*} [∀ j, Fintype (A j)]

/-- Separation of actual scalar translations at word depth m. -/
def ExponentialGap (T D : ℝ) (digit : (j : ℕ) → A j → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ u v, u ≠ v → Real.exp (-D * m) ≤
    |prefixValue (Real.exp (-T)) digit m u - prefixValue (Real.exp (-T)) digit m v|

def fineBits (diam T : ℝ) (q : ℕ) (digit : (j : ℕ) → A j → ℝ)
    (p : (j : ℕ) → PMF (A j)) (n : ℕ) : ℝ :=
  dyadicBits (prefixLaw (Real.exp (-T)) digit p (depth diam T n)).toMeasure ((q + 1) * n)

theorem eventually_fine_entropy {diam T D : ℝ} (hd : 1 ≤ diam) (hT : 0 < T)
    (q : ℕ) (hq : D / T < ((q + 1 : ℕ) : ℝ)) (digit : (j : ℕ) → A j → ℝ)
    (p : (j : ℕ) → PMF (A j)) (gap : ExponentialGap T D digit) :
    ∀ᶠ n : ℕ in atTop, fineBits diam T q digit p n =
      (∑ j ∈ range (depth diam T n), nats (p j)) / Real.log 2 := by
  filter_upwards [(depth_atTop (diam := diam) hT).eventually gap,
    fine_mesh_le_gap hd hT q hq] with n sep mesh
  exact fine_dyadic_entropy _ _ _ _ _ (fun u v huv => mesh.trans (sep u v huv))

/-- If the mean digit entropy on this path tends to J nats per stride, the
fine spatial entropy in bits divided by the coarse dyadic level tends to J/T. -/
theorem fine_entropy_limit {diam T D J : ℝ} (hd : 1 ≤ diam) (hT : 0 < T)
    (q : ℕ) (hq : D / T < ((q + 1 : ℕ) : ℝ)) (digit : (j : ℕ) → A j → ℝ)
    (p : (j : ℕ) → PMF (A j)) (gap : ExponentialGap T D digit)
    (mean : Tendsto (fun m : ℕ => (∑ j ∈ range m, nats (p j)) / m) atTop (𝓝 J)) :
    Tendsto (fun n : ℕ => fineBits diam T q digit p n / n) atTop (𝓝 (J / T)) := by
  have hdepth := depth_atTop (diam := diam) hT
  have hlim := ((mean.comp hdepth).mul (depth_ratio hd hT)).div_const (Real.log 2)
  have htwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show J * (Real.log 2 / T) / Real.log 2 = J / T by field_simp] at hlim
  apply hlim.congr'
  filter_upwards [eventually_fine_entropy hd hT q hq digit p gap,
    hdepth.eventually (eventually_gt_atTop 0)] with n he hm
  rw [he]
  change ((∑ j ∈ range (depth diam T n), nats (p j)) / depth diam T n *
    ((depth diam T n : ℝ) / n)) / Real.log 2 = _
  have hm' : (depth diam T n : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

end
end BanajiYu.Prefix

#print axioms BanajiYu.Prefix.eventually_fine_entropy
#print axioms BanajiYu.Prefix.fine_entropy_limit
