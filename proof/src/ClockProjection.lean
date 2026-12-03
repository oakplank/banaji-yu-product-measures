import StridePrefixes
import GradientSeparation
import RenewalLaw

/-! One finite alphabet covers every signed lattice path. We count physical block
pairs before selecting a path. No measurable choice of a path-dependent indexing
of its legal histories is needed. -/

namespace BanajiYu.Signed
open Finset MeasureTheory Filter Prefix
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

private def identityAff : Aff := ⟨1,0⟩

private theorem endpoint_congr {f h : ℕ → Aff} (r j : ℕ) (x : ℝ)
    (same : ∀ t, r ≤ t → t < r+j → f t = h t) :
    endpoint f r j x = endpoint h r j x := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    simp only [endpoint]
    rw [same r le_rfl (by omega), ih (r+1) (fun t ht h' => same t (by omega) (by omega))]

private theorem endpoint_add (f : ℕ → Aff) (r a b : ℕ) (x : ℝ) :
    endpoint f r (a+b) x = endpoint f r a (endpoint f (r+a) b x) := by
  induction a generalizing r with
  | zero => simp [endpoint]
  | succ a ih =>
    rw [Nat.succ_add, endpoint, endpoint, ih (r+1), show r+1+a = r+(a+1) by omega]

private theorem endpoint_identity (r j : ℕ) (x : ℝ) :
    endpoint (fun _ => identityAff) r j x = x := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih => rw [endpoint, ih]; simp [identityAff, Aff.eval]

private theorem endpoint_pad (f : ℕ → Aff) {a b : ℕ} (h : a ≤ b) (x : ℝ) :
    endpoint (fun t => if t < a then f t else identityAff) 0 b x = endpoint f 0 a x := by
  rw [show b = a + (b-a) by omega, endpoint_add, Nat.zero_add]
  have tail := endpoint_congr (f := fun t => if t < a then f t else identityAff)
    (h := fun _ => identityAff) a (b-a) x (fun t ht _ => ite_eq_right (Nat.not_lt_of_ge ht))
  rw [tail, endpoint_identity]
  exact endpoint_congr _ _ _ (fun t _ ht => ite_eq_left (by simpa using ht))

variable {k n : ℕ} {g : ℝ} (C : Fin k → Coordinate n g)

abbrev Slot := (i : Fin k) → Option (Rule (Fin (C i).size) n × Rule (Fin (C i).size) n)
abbrev Codes (p m : ℕ) := Fin (m*p) → Slot C

private def readCode (p m : ℕ) (a : Codes C p m) (i : Fin k) (second : Bool) (t : ℕ) : Aff :=
  if h : t < m*p then
    match a ⟨t,h⟩ i with
    | none => identityAff
    | some pair =>
      let R := if second then pair.2 else pair.1
      full (C i).sys R R.thick
  else identityAff

private def scaleAt (b : ℕ × Bool) : ℝ := (if b.2 then -1 else 1) * Real.exp ((b.1:ℝ)*g)

private def coefficient (a0 : Fin k → ℕ × Bool) (p m : ℕ) (a : Codes C p m) (i : Fin k) :=
  scaleAt (g := g) (a0 i) *
    (endpoint (readCode C p m a i false) 0 (m*p) (C i).sys.lo -
     endpoint (readCode C p m a i true) 0 (m*p) (C i).sys.lo)

private def addressed (P : Paths C) (u : Histories C P) (i : Fin k) (r : ℕ) :
    Rule (Fin (C i).size) n := ⟨((P i).rule r).thin, (u i r).val⟩

private def encode (P : Paths C) (u v : Histories C P) (p m : ℕ) : Codes C p m :=
  fun t i => if (t:ℕ) < cuts C P p i m then
    some (addressed C P u i t, addressed C P v i t) else none

theorem encode_displacement (P : Paths C) (u v : Histories C P) (p m : ℕ) (i : Fin k) :
    coefficient C (fun j => ((P j).age,(P j).reflected)) p m (encode C P u v p m) i =
    displacement C P p u v m i := by
  let a := encode C P u v p m
  let c := cuts C P p i m
  have hc : c ≤ m*p := cut_le (P i) p m
  have dec (b : Bool) :
      readCode C p m a i b = fun t => if t < c then chosen (P i) ((if b then v else u) i) t
        else identityAff := by
    funext t
    by_cases ht : t<c
    · have hm : t<m*p := lt_of_lt_of_le ht hc
      cases b <;> simp [readCode, a, encode, hm, ht, c, addressed, chosen, full] at *
    · by_cases hm : t<m*p
      · simp [readCode, a, encode, hm, ht, c] at *
      · simp [readCode, hm, ht]
  change scaleAt (g := g) (_,_) * (endpoint (readCode C p m a i false) 0 (m*p) _ -
    endpoint (readCode C p m a i true) 0 (m*p) _) = _
  rw [dec false, dec true, endpoint_pad _ hc, endpoint_pad _ hc]
  rfl

/-- Explicit value for an admissible projected separation rate. -/
theorem exists_rate {T ζ : ℝ} (hT : 0 < T) (hs : 0 < ζ) (A : ℕ) :
    ∃ D > (0:ℝ), (A:ℝ) * (Real.exp (-D)/Real.exp (-T))^ζ < 1 := by
  let L := Real.log ((A:ℝ)+2)
  let D := T + L/ζ
  have hA : 0 < (A:ℝ)+2 := by positivity
  have hL : 0 < L := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) A])
  refine ⟨D, add_pos hT (div_pos hL hs), ?_⟩
  rw [← Real.exp_sub, ← Real.exp_mul]
  have arg : (-D - -T)*ζ = -L := by dsimp [D]; field_simp; ring
  rw [arg, Real.exp_neg, Real.exp_log hA, ← div_eq_mul_inv, div_lt_one hA]
  linarith

variable {d : ℕ} (V : Fin (d+1) → Coordinate n g)

/-- For almost every independent coefficient vector the conclusion holds
simultaneously on every legal lattice path, at the actual stride digits. -/
theorem ae_all_paths_gap (hg : 0 < g) (p : ℕ) (hp : 0 < p)
    (μ : Fin (d+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ζ : ℝ) (hζ : 0 < ζ) (K : ℝ≥0)
    (mass : ∀ i y s, 0 < s → μ i (Metric.ball y s) ≤ ENNReal.ofReal ((K:ℝ)*s^ζ)) :
    ∃ D > (0:ℝ), ∀ᵐ e ∂Measure.pi μ, ∀ P : Paths V,
      Prefix.ExponentialGap ((p:ℝ)*g) D (digit V P p e) := by
  classical
  let T := (p:ℝ)*g
  let A := (Fintype.card (Slot V))^p
  obtain ⟨D,hD,hrate⟩ := exists_rate (T := T) (mul_pos (by exact_mod_cast hp) hg) hζ A
  let count := fun m => Fintype.card (Codes V p m)
  have hcount (m : ℕ) : count m ≤ A^m := by
    change Fintype.card (Fin (m*p) → Slot V) ≤ (Fintype.card (Slot V)^p)^m
    rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm m p]
  have generic (a0 : Fin (d+1) → ℕ × Bool) :
      ∀ᵐ e ∂Measure.pi μ, ∀ᶠ m : ℕ in atTop, ∀ a : Codes V p m,
      (∃ i, Real.exp (-T)^m ≤ |coefficient V a0 p m a i|) →
      Real.exp (-D)^m ≤ |∑ i, coefficient V a0 p m a i * e i| := by
    let coef := fun m (l : Fin (count m)) (_ : Unit) i =>
      coefficient V a0 p m ((Fintype.equivFin _).symm l) i
    have h := BanajiYu.ae_exponential_projected_separation (Measure.dirac ()) μ count A hcount
      coef (fun _ _ _ => measurable_const) (Real.exp (-T)) (Real.exp (-D)) ζ
      (Real.exp_pos _) (Real.exp_pos _) K hrate mass
    filter_upwards [h] with e he
    obtain ⟨⟨⟩,hunit⟩ := he.exists
    filter_upwards [hunit] with m hm
    intro a
    simpa only [coef, Equiv.symm_apply_apply] using hm (Fintype.equivFin _ a)
  refine ⟨D,hD,?_⟩
  filter_upwards [ae_all_iff.mpr generic] with e he
  intro P
  let a0 := fun i => ((P i).age,(P i).reflected)
  filter_upwards [he a0] with m hm
  intro w z hwz
  obtain ⟨u,hu⟩ := exists_realization V P p w
  obtain ⟨v,hv⟩ := exists_realization V P p z
  obtain ⟨i,hi⟩ := coordinate_gap V P p hg hwz u v hu hv
  have hpow (x : ℝ) : Real.exp (-x)^m = Real.exp (-x*(m:ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
  have h := hm (encode V P u v p m)
  simp only [a0, encode_displacement, hpow] at h
  rw [prefix_difference V P p e w z u v hu hv]
  exact h ⟨i,hi⟩

end
end BanajiYu.Signed

#print axioms BanajiYu.Signed.encode_displacement
#print axioms BanajiYu.Signed.exists_rate
#print axioms BanajiYu.Signed.ae_all_paths_gap

