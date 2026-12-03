import StationaryRows

/-! At the physical stopping depth the extra fine entropy of the prefix is
sublinear in probability whenever the actual scalar entropy rate is subcritical. -/
namespace BanajiYu.Stationary
open Finset Filter MeasureTheory ProbabilityTheory Prefix Components TailMass
open scoped ENNReal Topology BigOperators MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Type*} [∀ u,Fintype (A u)] [∀ u,MeasurableSpace (A u)] [∀ u,MeasurableSingletonClass (A u)]
    (T : Ω → Ω) (d : (u : Ω) → A u → ℝ) (p : (u : Ω) → PMF (A u))

theorem prefix_extra_small (stat : MeasurePreserving T P P) {b M rad : ℝ} (hb : 0<b) (hlt : b<1)
    (hM : 0≤M) (hr : M/(1-b) ≤ rad) (hd : ∀ v z,|d v z| ≤ M)
    (mn : MeasurableLaw (law T d p b)) (low : LowerWindows P (law T d p b) rad)
    (K : ℕ → ℕ) (q L : ℕ) (hq : 0<q) (hs : ∀ n,b^(K n) ≤ mesh n) (hL : ∀ n,mesh n ≤ (L:ℝ)*b^(K n))
    (sub : upperRate P (law T d p b) rad < Real.log 2) :
    TendstoInMeasure P (fun n w => prefixExtra b d p (K n) n (q*n) (orbit T w)/((q*n:ℕ):ℝ)) atTop (fun _ => 0) := by
  let X := fun n w => prefixExtra b d p (K n) n (q*n) (orbit T w)
  let B := Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1
  have hB : 0≤B := by dsimp [B]; linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*(⌈(L:ℝ)⌉₊:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) ⌈(L:ℝ)⌉₊])]
  have lg := Real.log_pos one_lt_two
  apply (small_events _).mpr
  intro t ht ρ hρ
  obtain ⟨ε,he,he1,diam,ha,sub',sm⟩ := small_threshold _ rad t L sub ht
  let V := fun n w => prefixHigh b d p (b^(K n)) rad ε (K n) n (q*n) (orbit T w)
  let η := ((t-ε*Real.log 2)/2)/(Real.log 2+B)
  have base := add_pos_of_pos_of_nonneg lg hB
  have ηp : 0<η := div_pos (half_pos (sub_pos.mpr sm)) base
  have vlim := rows_vanish T d p stat hb hlt hM hr hd mn low K q L hq hs hL he he1 diam ha sub'
  have ev := (small_events V).mp vlim η ηp ρ hρ
  have div := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 3).comp (mul_width_atTop hq)
  filter_upwards [ev,div.eventually_lt_const (half_pos (sub_pos.mpr sm)),eventually_gt_atTop (0:ℕ)] with n good small hn
  let m := q*n
  have hm : 0 < m := Nat.mul_pos hq hn
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  change 3/(m:ℝ) < (t-ε*Real.log 2)/2 at small
  apply (measureReal_mono (s₂ := {w | η ≤ |V n w|}) ?_).trans_lt good
  intro w hw
  by_contra nope
  have v : |V n w| < η := lt_of_not_ge nope
  have vn : V n w < η := (le_abs_self _).trans_lt v
  have vp : 0≤V n w := (prefix_high_bounds d p hb hlt hM hr hd _ _ _ _ _ (orbit T w)).1
  have nn : 0≤X n w := prefix_extra_nonneg d p hb hlt hM hr hd _ _ _ (orbit T w)
  change t ≤ |X n w/(m:ℝ)| at hw
  rw [abs_of_nonneg (div_nonneg nn mr.le)] at hw
  have pref := prefix_input_mass (rulePrefix b d p (K n) (orbit T w)).toMeasure
    (rule_prefix_support d p hb hlt hM hr hd _ (orbit T w)) (pow_pos hb (K n)) n m hm (hs n) (hL n) he.le
  change X n w ≤ ε*m*Real.log 2+3+V n w*(m*Real.log 2+Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1) at pref
  have eq : (ε*m*Real.log 2+3+V n w*(m*Real.log 2+Real.log (2*(⌈(L:ℝ)⌉₊:ℝ)+1)+1))/m =
      ε*Real.log 2+3/m+V n w*(Real.log 2+B/m) := by dsimp [B]; field_simp; ring
  have br := div_le_self hB one
  have up := (div_le_div_of_nonneg_right pref mr.le).trans_eq eq
  have vl := (lt_div_iff₀ base).mp vn
  have vv := mul_le_mul_of_nonneg_left (add_le_add (le_refl (Real.log 2)) br) vp
  linarith

theorem bits_inverse (stat : MeasurePreserving T P P) {τ M rad : ℝ} (hτ : 0<τ) (hM : 0≤M)
    (hr : M/(1-Real.exp (-τ)) ≤ rad) (diam : 1≤2*rad) (hd : ∀ v z,|d v z| ≤ M)
    (mn : MeasurableLaw (law T d p (Real.exp (-τ)))) (low : LowerWindows P (law T d p (Real.exp (-τ))) rad)
    (q : ℕ) (hq : 0<q) (sub : upperRate P (law T d p (Real.exp (-τ))) rad < Real.log 2) :
    TendstoInMeasure P (fun n w =>
      fineBits (2*rad) τ q (fun j => d (T^[j] w)) (fun j => p (T^[j] w)) n/n -
      fineBits (2*rad) τ 0 (fun j => d (T^[j] w)) (fun j => p (T^[j] w)) n/n) atTop (fun _ => 0) := by
  let b := Real.exp (-τ)
  let K := depth (2*rad) τ
  let f := fun n w => prefixExtra b d p (K n) n (q*n) (orbit T w)/((q*n:ℕ):ℝ)
  let C := (q:ℝ)/Real.log 2
  have lg := Real.log_pos one_lt_two
  have cp : 0<C := div_pos (Nat.cast_pos.mpr hq) lg
  obtain ⟨L,cut⟩ := original_stop_comparable diam hτ
  have lim := prefix_extra_small T d p stat (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ))
    hM hr hd mn low K q L hq (fun n => (cut n).1) (fun n => (cut n).2) sub
  apply (small_events _).mpr
  intro t ht ρ hρ
  filter_upwards [(small_events f).mp lim (t/C) (div_pos ht cp) ρ hρ,eventually_gt_atTop (0:ℕ)] with n good hn
  apply (measureReal_mono (s₂ := {w | t/C ≤ |f n w|}) ?_).trans_lt good
  intro w hw
  let π := (rulePrefix b d p (K n) (orbit T w)).toMeasure
  have q0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have n0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have eqn : fineBits (2*rad) τ q (fun j => d (T^[j] w)) (fun j => p (T^[j] w)) n/n -
      fineBits (2*rad) τ 0 (fun j => d (T^[j] w)) (fun j => p (T^[j] w)) n/n = f n w*C := by
    change dyadicBits π ((q+1)*n)/n-dyadicBits π ((0+1)*n)/n =
      ((dyadicBits π (n+q*n)-dyadicBits π n)*Real.log 2)/((q*n:ℕ):ℝ)*((q:ℝ)/Real.log 2)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (q*n) n,Nat.cast_mul]
    field_simp [lg.ne']
  have h' : t ≤ |f n w| * C := by simpa only [Set.mem_ofPred_eq,eqn,abs_mul,abs_of_pos cp] using hw
  exact (div_le_iff₀ cp).mpr h'

end
end BanajiYu.Stationary

#print axioms BanajiYu.Stationary.prefix_extra_small
#print axioms BanajiYu.Stationary.bits_inverse
