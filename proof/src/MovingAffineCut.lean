import OriginalInputSplit
import RealAdvance
import RealCutBound

/-! Finite private address prefixes leave exactly the original conditional
tail. Their signed contraction is set by the raw clock alone. -/
namespace BanajiYu.Signed.Coding
open Set Finset Filter MeasureTheory ProbabilityTheory Thin RealClock Prefix
open scoped BigOperators Topology
noncomputable section
variable {ι : Type*} [Fintype ι] (S : System ι)

theorem value_after {b : ℝ} (hb : 0≤b) (hlt : b<1) (bound : ∀ a,|(S.map a).scale|≤b)
    (w : ℕ → ι) (m : ℕ) : value S w=(wordMap S (fun j : Fin m => w j)).eval (value S (fun j => w (j+m))) := by
  let f := fun j => discount (fun i => (S.map (w i)).scale) j*(S.map (w j)).shift
  have su : Summable f := summable_value S hb hlt bound w
  rw [word_eval,value,← su.sum_add_tsum_nat_add m, value,← tsum_mul_left]
  apply congrArg₂ (·+·) rfl
  apply tsum_congr
  intro j
  change discount (fun i => (S.map (w i)).scale) (j+m)*(S.map (w (j+m))).shift=_
  have fac : discount (fun i => (S.map (w i)).scale) (j+m)=discount (fun i => (S.map (w i)).scale) m*
      discount (fun i => (S.map (w (i+m))).scale) j := by
    rw [Nat.add_comm j m,discount,prod_range_add]
    exact congrArg (fun x => discount (fun i => (S.map (w i)).scale) m*x)
      (prod_congr rfl (fun i _ => by rw [Nat.add_comm m i]))
  rw [fac,mul_assoc]

variable (q n : ℕ)
abbrev Private := Bool × Table S q n
abbrev privateLaw := digitMeasure (fun _ : ℕ => auxiliary S q n)

def privateInput (r : ℕ → Rule ι n) (z : ℕ → Private S q n) :=
  value (pairedSystem S n) (fun j => draw S q n (r j,z j))
def addressMap (r : ℕ → Rule ι n) (m : ℕ) (v : Word (Private S q n) m) :=
  wordMap (pairedSystem S n) (fun j : Fin m => draw S q n (r j,v j))

theorem private_after (G : SwapGeometry S n) (r : ℕ → Rule ι n) (z : ℕ → Private S q n) (m : ℕ) :
    privateInput S q n r z=(addressMap S q n r m (fun j : Fin m => z j)).eval
      (privateInput S q n (fun j => r (j+m)) (fun j => z (j+m))) :=
  value_after _ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (paired_quarter S n G) _ _

theorem address_scale (P : State S n) (m : ℕ) (v : Word (Private S q n) m) :
    (addressMap S q n P.rule m v).scale=RealClock.weight P m := by
  simp only [addressMap,wordMap,composition_scale,← List.ofFn_comp',List.prod_ofFn]
  calc
    _ = ∏ i : Fin m,slope S (P.rule i.val) := by
      apply prod_congr rfl
      intro i _
      exact drawn_scale S q n (P.rule i.val) (v i).1 (v i).2
    _ = _ := Fin.prod_univ_eq_prod_range (fun j => slope S (P.rule j)) m

theorem address_distance (G : SwapGeometry S n) (P : State S n) (z : ℕ → Private S q n) (m : ℕ) :
    |privateInput S q n P.rule z-(addressMap S q n P.rule m (fun j : Fin m => z j)).eval S.lo| ≤
      |RealClock.weight P m| *(S.hi-S.lo) := by
  rw [private_after S q n G P.rule z m]
  let r := fun j => P.rule (j+m)
  let u := fun j => z (j+m)
  have mem : privateInput S q n r u ∈ Icc S.lo S.hi :=
    input_mem S q n G r (fun j => (u j).1,fun j => (u j).2)
  simp only [Aff.eval,add_sub_add_left_eq_sub,← mul_sub,abs_mul,address_scale]
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr mem.1)]; linarith [mem.2]) (abs_nonneg _)

theorem calibrated_weight (P : State S n) (t : ℝ) (ht : 0≤t) :
    RealClock.weight P (RealClock.cut P t)=Real.exp (-t)*(RealClock.sign P*Real.exp (-P.age))*
      (RealClock.sign (advance P t ht)*Real.exp (advance P t ht).age) := by
  rw [sign_level,Real.exp_neg,Real.exp_neg]
  have hsign : RealClock.sign P*RealClock.sign P=1 := by unfold RealClock.sign; split <;> norm_num
  have h := Real.exp_ne_zero t
  have ha := Real.exp_ne_zero P.age
  field_simp
  rw [pow_two,hsign,mul_one]

end
end BanajiYu.Signed.Coding

#print axioms BanajiYu.Signed.Coding.value_after
#print axioms BanajiYu.Signed.Coding.private_after
#print axioms BanajiYu.Signed.Coding.address_distance
#print axioms BanajiYu.Signed.Coding.calibrated_weight
