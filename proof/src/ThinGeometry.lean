import ThinRedraw

/-! A common sufficiently long original word length separates every
nonzero thin orientation. No condition on the input ratios is added. -/
namespace BanajiYu.Signed.Thin
open Set Finset Filter MeasureTheory ProbabilityTheory Prefix
open scoped BigOperators Topology
noncomputable section
variable {ι : Type*} (S : System ι)

def flipShift (t : Word ι 2) := -shiftDifference S (t 0) (t 1)

structure SwapGeometry (n : ℕ) where
  lower : ℝ
  gap : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_lt : lower < 1
  gap_pos : 0 < gap
  scale_floor : ∀ R : Rule ι n,lower ≤ |slope S R|
  quarter : ∀ R : Rule ι n,|slope S R| ≤ 1/4
  adjusted : ∀ R : Rule ι n,|slope S R| *upper ≤ gap/4
  shift_floor : ∀ t,flipShift S t ≠ 0 → gap ≤ |flipShift S t|
  shift_ceil : ∀ t,|flipShift S t| ≤ upper

theorem uniform_word_scale {b : ℝ} (bound : ∀ i,|(S.map i).scale| ≤ b) (n : ℕ) (w : Word ι n) :
    |(wordMap S w).scale| ≤ b^n := by
  simp only [wordMap,composition_scale,← List.ofFn_comp',List.prod_ofFn,Finset.abs_prod]
  simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod₀ (s := univ)
    (fun i _ => abs_nonneg (S.map (w i)).scale) (fun i _ => bound (w i))

variable [Fintype ι] [Nonempty ι]

theorem original_swap_geometry : ∀ᶠ n : ℕ in atTop,Nonempty (SwapGeometry S n) := by
  classical
  let c := (univ : Finset ι).sup' univ_nonempty (fun i => |(S.map i).scale|)
  have bound (i : ι) : |(S.map i).scale| ≤ c := le_sup' (fun u => |(S.map u).scale|) (mem_univ i)
  let a := Classical.choice ‹Nonempty ι›
  have cp : 0 < c := (abs_pos.mpr (S.nonzero a)).trans_le (bound a)
  have clt : c < 1 := (sup'_lt_iff (univ_nonempty : (univ : Finset ι).Nonempty)).mpr fun i _ => S.contract i
  let f := fun t : Word ι 2 => if flipShift S t=0 then 1 else |flipShift S t|
  let d := (univ : Finset (Word ι 2)).inf' univ_nonempty f
  have dp : 0 < d := (lt_inf'_iff (univ_nonempty : (univ : Finset (Word ι 2)).Nonempty)).mpr fun t _ => by
    dsimp [f]; split
    · exact zero_lt_one
    · exact abs_pos.mpr ‹_›
  have dlo (t : Word ι 2) (ne : flipShift S t ≠ 0) : d ≤ |flipShift S t| := by
    simpa only [f,ite_eq_right ne] using (inf'_le f (mem_univ t) : d ≤ f t)
  let D := (∑ t : Word ι 2,|flipShift S t|)+1
  have Dp : 0 < D := by dsimp [D]; positivity
  have dhi (t : Word ι 2) : |flipShift S t| ≤ D := by
    have h := single_le_sum (f := fun z : Word ι 2 => |flipShift S z|) (fun z _ => abs_nonneg _) (mem_univ t)
    dsimp [D]; linarith
  let δ := min (1/4:ℝ) ((d/4)/D)
  have pos : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) Dp)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one cp.le clt
  filter_upwards [lim.eventually_lt_const pos] with n hn
  have sm (R : Rule ι n) : |slope S R| ≤ δ := by
    change |(wordMap S R.thin).scale*(wordMap S R.thick).scale| ≤ δ
    rw [abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (scale_le_one S _)).trans (uniform_word_scale S bound n R.thick)).trans hn.le
  let _ : Nonempty (Rule ι n) := ⟨⟨fun _ => a,fun _ => a⟩⟩
  let ρ := (univ : Finset (Rule ι n)).inf' univ_nonempty (fun R => |slope S R|)
  have low (R : Rule ι n) : ρ ≤ |slope S R| := inf'_le _ (mem_univ R)
  have ρp : 0 < ρ := (lt_inf'_iff (univ_nonempty : (univ : Finset (Rule ι n)).Nonempty)).mpr
    fun R _ => abs_pos.mpr (slope_ne S R)
  have qtr (R : Rule ι n) := (sm R).trans (min_le_left _ _)
  let R : Rule ι n := ⟨fun _ => a,fun _ => a⟩
  exact ⟨⟨ρ,d,D,ρp,((low R).trans (qtr R)).trans_lt (by norm_num),dp,low,qtr,
    fun R => (le_div_iff₀ Dp).mp ((sm R).trans (min_le_right _ _)),dlo,dhi⟩⟩

end
end BanajiYu.Signed.Thin

#print axioms BanajiYu.Signed.Thin.original_swap_geometry
