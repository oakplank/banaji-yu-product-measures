import MeanRateLimit

/-! A true observed entropy rate leaves sublinear room between the entropy
increment from n to n+qn and the entropy at qn. -/
namespace BanajiYu.Components
open Filter
open scoped Topology
noncomputable section

lemma mul_width_atTop {q : ℕ} (hq : 0 < q) : Tendsto (fun n : ℕ => q*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id

theorem mean_increment_budget (H : ℕ → ℝ) (α C : ℝ) (q : ℕ) (hq : 0 < q)
    (lim : Tendsto (fun n : ℕ => H n/n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => (H (n+q*n)-H n-H (q*n)+C)/((q*n:ℕ):ℝ)) atTop (𝓝 0) := by
  have scale (d : ℕ) (hd : 0 < d) :
      Tendsto (fun n : ℕ => H (d*n)/n) atTop (𝓝 ((d:ℝ)*α)) := by
    have h := (tendsto_const_nhds (x := (d:ℝ))).mul (lim.comp (mul_width_atTop hd))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (d:ℝ)*(H (d*n)/((d*n:ℕ):ℝ)) = H (d*n)/n
    have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp
  have q0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h := (((scale (q+1) (by omega)).sub lim).sub (scale q hq)).add
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C)
  have div := h.div_const (q:ℝ)
  have point : (((q+1:ℕ):ℝ)*α-α-(q:ℝ)*α+0)/(q:ℝ)=0 := by push_cast; ring
  rw [point] at div
  apply div.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change (H ((q+1)*n)/n-H n/n-H (q*n)/n+C/n)/(q:ℝ) = _
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (q*n) n,Nat.cast_mul]
  field_simp

end
end BanajiYu.Components

#print axioms BanajiYu.Components.mean_increment_budget
