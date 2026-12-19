import A211384Track22StepJump
import A211384Track22SpanSuccessor

/-!
# Bounding the loss by the jump at the base
-/
namespace A211384Rounding

variable {p q z j m u r x y : Nat}

theorem Crossing.loss_slots (h : Crossing p q z) :
    multiplier (p*q*z)*Q p z ≤ (slots p q z+1)*Q p (q*z) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hc : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod hp hq (by omega))]
    exact modulus_pos _
  have ht : G p q z≤(slots p q z+1)*C p q z := by
    have he := (after_spec (u:=G p q z-1) hc).1
    unfold afterGrid roundTo at he
    rw [Nat.succ_mul,slots]
    omega
  have he : H p q z*Q p z=G p q z*Q p (q*z) := by
    apply Nat.eq_of_mul_eq_mul_right (positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z)))
    rw [Nat.mul_assoc (G ..),quot,←Nat.mul_assoc p q,balance hp hq hz,
      Nat.mul_assoc (Q p z),quot,Nat.mul_assoc (H ..)]
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [Nat.mul_right_comm,top_multiplier hp hq hz,he,Nat.mul_right_comm (slots .. + 1)]
  exact Nat.mul_le_mul_right _ ht

theorem loss_jump_bound (hr : 0<r) (hm : 0<m) (hs : m*u≤(j+1)*r) (hj : j*(4*y)<m*x) :
    4*(u-r)*y<r*x := by
  suffices hi : 4*u*y<r*(x+4*y) from by
    rw [Nat.mul_add r,Nat.mul_left_comm r 4,←Nat.mul_assoc 4 r] at hi
    rw [Nat.mul_sub,Nat.sub_mul]
    have hpos := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    have hx := Nat.pos_of_mul_pos_left hpos
    have := Nat.mul_pos hr hx
    omega
  have hl := Nat.mul_le_mul_right (4*y) hs
  rw [Nat.succ_mul j r,Nat.add_mul (j*r),Nat.mul_right_comm j,Nat.mul_comm (j*_) r] at hl
  have hh := Nat.mul_lt_mul_of_pos_left hj hr
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  rw [Nat.mul_add r,Nat.mul_add m]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_le_of_lt hl
    (Nat.add_lt_add_of_lt_of_le (by rw [Nat.mul_left_comm m];exact hh)
      (Nat.le_mul_of_pos_left _ hm)))

theorem Peak.loss_price (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hl : 2*Q p (q*z)<Q p z) :
    4*(Q p z-Q p (q*z))*(a (z-1)+2)<Q p (q*z)*a z := by
  have hc := h.crossing (Nat.le_trans (by decide : 3≤26) hz)
  have ht := hc.loss_slots
  have hp := hc.hp
  have hq := hc.hq
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p)
    (by omega : 0<q)) (by omega : 0<z))
  have hr := q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rcases h.step_jump hz hs hf with ⟨he,he'⟩|⟨hj,_⟩
  · rw [he,he',Nat.one_mul] at ht
    exact False.elim (Nat.not_lt_of_ge ht hl)
  exact loss_jump_bound hr hm ht hj

end A211384Rounding
#print axioms A211384Rounding.Crossing.loss_slots
#print axioms A211384Rounding.loss_jump_bound
#print axioms A211384Rounding.Peak.loss_price
