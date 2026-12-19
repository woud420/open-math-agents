import A211384Track22SevenCompare

/-!
# Excluding the short interval for large jumps at 7qr
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem close_limit (hv : 0<v) (hw : w≤b^5*v) (hd : d*d≤b^4*v)
    (hh : v*v≤b^4*d*w) : v≤b^22 := by
  have hu := Nat.le_trans hh (Nat.mul_le_mul_left _ hw)
  rw [←Nat.mul_assoc] at hu
  have hs := Nat.le_of_mul_le_mul_right hu hv
  have hj := Nat.mul_le_mul hs hs
  have hi : v*v≤b^18*(d*d) := by
    apply Nat.le_trans hj
    rw [show 18=4+5+(4+5) from rfl,Nat.pow_add,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [show 22=18+4 from rfl,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ hd)

theorem Prior.seven_close (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 320≤q) (hl : 2*q+3≤r) (hn : 2*(7*(q*r))<n) (hc : Q 2 (7*(q*r))≤b)
    (hm : a (7*(q*r))≤b*modulus (7*(q*r))) (hs : 2*r≤7*q) :
    Q 7 q≤b^22 := by
  have ht := h.seven_balance hq hr hh (by omega) hn hc hm
  obtain ⟨h₁,h₂,_,h₄⟩ := odd_grid_low h sevenPrime hq hr (by decide) (by omega)
    (by omega) hn hc
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hv := h.close_square hq.large hr.large (by omega) h₁ h₂ h₄
    (close_placement (by omega) hl hs) (by omega) (Nat.le_refl _)
  exact close_limit (q_pos (by decide) (by omega)) ht.1 ht.2.2 hv

end A211384Rounding
#print axioms A211384Rounding.close_limit
#print axioms A211384Rounding.Prior.seven_close
