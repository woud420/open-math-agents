import A211384Track22FiniteCofaceSlowBoth

/-!
# A power bound for the slot count at any size of the decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_slots (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 26≤w) (hi : 0< i) (he : 4*i≤p) (hu : 16*i^2≤q)
    (hd : Q p (w+1)*k<b*Q p w) (hk : 0<k) :
    k^(i+1)*slots p q (w+1)^i*a w<b^(i+1)*multiplier (p*q*(w+1))^i*a (3*w) := by
  have ha := h.slow_both hp hq hw hi he hu hd hk
  have hb := origin_slots_upper (h.crossing (by omega))
  have hc := Nat.pow_le_pow_left (Nat.le_of_lt hb) i
  rw [Nat.mul_pow,Nat.mul_pow] at hc
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p)
    (by omega : 0<q)) (by omega : 0<w+1))
  apply Nat.lt_of_mul_lt_mul_right (a:=Q p (q*(w+1))^i)
  calc
    _ = k^(i+1)*(slots p q (w+1)^i*Q p (q*(w+1))^i)*a w := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (k^(i+1)) hc)
    _ = multiplier (p*q*(w+1))^i*(k^(i+1)*Q p (w+1)^i*a w) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos hm)
    _ = _ := by ring

theorem Peak.slow_falls (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 26≤w) (hi : 0< i) (he : 4*i≤p) (hu : 16*i^2≤q)
    (hd : FallsAt p (w+1) k) (hk : 0<k) :
    (k*a w)^(i+1)*slots p q (w+1)^i*a w<
      (a w+1+3*k)^(i+1)*multiplier (p*q*(w+1))^i*a (3*w) := by
  unfold FallsAt at hd
  rw [Nat.add_sub_cancel,Nat.mul_comm k,Nat.mul_assoc] at hd
  exact h.slow_slots hp hq hw hi he hu hd (Nat.mul_pos hk (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_slots
#print axioms A211384Rounding.Peak.slow_falls
