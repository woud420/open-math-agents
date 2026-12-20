import A211384Track22CofaceForwardWindow

/-!
# Charging the entire quotient loss to growth in the short interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.forward_fits (h : Peak p q z) (hp : 5≤p) (hq : p≤q) :
    FitsBelow p q z (forwardEnd p z) := by
  obtain ⟨ha,hb,hc,_,_⟩ := forward_end hp h.base
  have hz := h.base
  have ho := odd_prime_not_even h.pair.left (by omega)
  obtain ⟨v,hv,hl,hu⟩ := ceil_mul (by omega : 0<forwardEnd p z)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  refine ⟨p-2,v,by omega,hv,.inl (by omega),ha,hl,?_⟩
  have hh := Nat.mul_lt_mul_of_pos_left hu (by omega : 0<p-2)
  have hi := Nat.mul_le_mul_right z hq
  have hj := Nat.le_mul_of_pos_right p (by omega : 0<z)
  have he : p*q*z=(p-2)*(q*z)+2*(q*z) := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega),Nat.mul_assoc]
  rw [Nat.mul_add] at hh
  omega

theorem Peak.forward_price (h : Peak p q z) (hz : 3≤z)
    (ht : 1<t) (hf : FitsBelow p q z t) :
    slots p q z*a z<multiplier (p*q*z)*a t := by
  have hy := origin_slots_upper (h.crossing hz)
  have he := Nat.mul_lt_mul_of_pos_right hy (positive (by omega : 0<z))
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large)) (by omega : 0<z))
  have hh := Nat.mul_lt_mul_of_pos_left (h.forward ht hf) hm
  rw [Nat.mul_right_comm,Nat.mul_assoc (multiplier ..)] at he
  rw [←Nat.mul_assoc (multiplier ..) (Q p (q*z)),Nat.mul_right_comm (multiplier ..) (Q p (q*z))] at hh
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans he hh)

end A211384Rounding
#print axioms A211384Rounding.Peak.forward_fits
#print axioms A211384Rounding.Peak.forward_price
