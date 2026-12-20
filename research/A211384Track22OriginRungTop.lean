import A211384Track22OriginRungProduct
import A211384Track22OriginRungBuild

/-!
# Two more powers at the top modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_grow (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)^3<3*multiplier (p*q*z)*a z := by
  have hy := step_base_size (by omega : 26≤z)
  have h₁ := h.price_square_high hz hs hf hh
  have h₂ := origin_slots_upper (h.crossing (by omega))
  have ht : slots p q z*a (z-1)^2<multiplier (p*q*z)*a z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Q p z)
    rw [Nat.mul_assoc,Nat.mul_comm (_^2),Nat.mul_right_comm (multiplier ..)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt h₁))
      (by rw [←Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_right h₂ (positive (by omega)))
  rw [Nat.pow_succ',Nat.mul_assoc]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : a (z-1)≤3*slots p q z))
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left ht (by decide)

theorem Peak.rung_extend (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hq : 3≤q)
    (hf' : a (z-1)^k<c*a (p*z)) :
    a (z-1)^(k+2)<3*c*multiplier (p*q*z)^2*modulus (p*q*z) := by
  have ht := Nat.lt_of_lt_of_le (h.rung_grow hz hs hf hh)
    (Nat.mul_le_mul_left _ (Nat.le_trans (h.symm.interp_half (by omega) hq)
      (Nat.mul_le_mul_left _ (term_mono (show (z+1)/2≤z-1 by omega)))))
  rw [Nat.pow_succ _ 2,←Nat.mul_assoc _ (Q ..)] at ht
  have hu := Nat.lt_of_mul_lt_mul_right ht
  rw [Nat.pow_add]
  apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hf' hu)
  have hv := multiplier_eq (Nat.mul_pos
    (Nat.mul_pos (by have := h.pair.left.large;omega : 0<p) (by omega : 0<q)) (by omega : 0<z))
  rw [show a (p*q*z)=Q q (p*z)*a (p*z) by rw [quot,Nat.mul_comm p q,Nat.mul_assoc]] at hv
  rw [Nat.pow_two,Nat.mul_assoc (3*c),Nat.mul_assoc (multiplier ..),hv]
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_grow
#print axioms A211384Rounding.Peak.rung_extend
