import ThinGeometry
import ThinCoefficients
import RealTypical

/-! Visits to one genuine raw rule give positive density of nonzero
coefficients. The law below keeps all the other thin swaps too. -/
namespace BanajiYu.Signed.Thin
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix RealClock Components Metric
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

def visits {R : Type*} (r : ℕ → R) (v : R) (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter fun j => r j=v

theorem iid_visits {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (q : PMF R) (v : R) (pos : 0 < q v) :
    ∀ᵐ r ∂digitMeasure (fun _ : ℕ => q),∀ᶠ n : ℕ in atTop,(q v).toReal/2*n ≤ (visits r v n).card := by
  classical
  let f := fun u : R => if u=v then (1:ℝ) else 0
  have mean : ∑ u,(q u).toReal*f u=(q v).toReal := by simp [f,mul_ite]
  have hp := ENNReal.toReal_pos pos.ne' (q.apply_ne_top v)
  filter_upwards [iid_reward_mean q f] with r hr
  rw [mean] at hr
  filter_upwards [hr.eventually_const_lt (show (q v).toReal/2 < (q v).toReal by linarith),eventually_gt_atTop (0:ℕ)] with n hn hpos
  have h := (lt_div_iff₀ (Nat.cast_pos.mpr hpos)).mp hn
  simpa only [f,sum_boole,visits] using h.le

variable {ι : Type*} [Fintype ι] {n : ℕ} (S : System ι)
abbrev amplitudes (r : ℕ → Rule ι n) := coefficient (fun j => slope S (r j)) (fun j => flipShift S (r j).thin)

theorem original_thin_power (G : SwapGeometry S n) (q : PMF (Rule ι n)) (v : Rule ι n)
    (pos : 0 < q v) (moved : flipShift S v.thin ≠ 0) :
    ∃ s > (0:ℝ),∀ᵐ w ∂stationaryCoordinate S q,∃ K : ℝ≥0,∀ y r,0 < r →
      binaryLaw (amplitudes S w.rule) (ball y r) ≤ ENNReal.ofReal ((K:ℝ)*r^s) := by
  classical
  let θ := (q v).toReal/2
  have hp : 0 < θ := half_pos (ENNReal.toReal_pos pos.ne' (q.apply_ne_top v))
  let s := θ*Real.log 2/(-Real.log G.lower)
  refine ⟨s,div_pos (mul_pos hp (Real.log_pos one_lt_two)) (neg_pos.mpr (Real.log_neg G.lower_pos G.lower_lt)),?_⟩
  filter_upwards [stationary_rule_ae S q (iid_visits q v pos)] with w hw
  let σ := fun j => slope S (w.rule j)
  let d := fun j => flipShift S (w.rule j).thin
  have geom := coefficient_decay (σ := σ) (d := d) G.gap_pos G.lower_pos
    (fun j => G.scale_floor _) (fun j => G.quarter _) (fun j => G.adjusted _) (fun j => G.shift_ceil _)
    (fun j => G.shift_floor _)
  have density : ∀ᶠ m : ℕ in atTop,θ*m ≤ (markedPrefix (amplitudes S w.rule) m).card := by
    filter_upwards [hw] with m hm
    apply hm.trans
    exact_mod_cast Finset.card_le_card (show visits w.rule v m ⊆ markedPrefix (amplitudes S w.rule) m from by
      intro j hj
      obtain ⟨lt,equal⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨lt,mul_ne_zero (prod_ne_zero_iff.mpr (fun t _ => slope_ne S _)) ?_⟩
      change flipShift S (w.rule j).thin ≠ 0
      rwa [equal])
  exact (density_power geom.1 G.gap_pos G.lower_pos G.lower_lt hp density geom.2.1 geom.2.2).2

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.iid_visits
#print axioms BanajiYu.Signed.Thin.original_thin_power
