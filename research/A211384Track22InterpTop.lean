import A211384Track22InterpPrice

/-!
# A pointwise upper bound from the quotient at the opposite end
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.interp_top (h : Prior (p*q*z)) (hd : 1<d) (hu : 0<u) (hv : 0<v)
    (ho : ¬2∣u ∨ ¬2∣v) (hl : z≤u*d) (hr : q*z≤v*d) (ht : u*(v*d)<p*q*z)
    (hz : 0<q*z) :
    a z≤Q p (q*z)*a d := by
  have hh := Nat.le_trans (Nat.mul_le_mul (term_mono hl) (term_mono hr))
    (Nat.le_trans (h.product hu hv hd ho ht) (Nat.mul_le_mul_right _ (term_mono (Nat.le_of_lt ht))))
  rw [Nat.mul_assoc p q z,←quot p (q*z),Nat.mul_right_comm (Q p (q*z))] at hh
  exact Nat.le_of_mul_le_mul_right hh (positive hz)

theorem Peak.interp_half (h : Peak p q z) (hz : 26≤z) (hp : 3≤p) :
    a z≤Q p (q*z)*a ((z+1)/2) := by
  have hq := h.pair.right.large
  have hv := Nat.mul_le_mul_left q (show z≤2*((z+1)/2) by omega)
  have hu := Nat.mul_le_mul_left q (show 2*((z+1)/2)≤z+1 by omega)
  rw [Nat.mul_left_comm] at hv
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_one] at hu
  have hh := Nat.mul_le_mul_right (q*z) hp
  have hi := Nat.mul_le_mul_left q (show 8≤z by omega)
  have hj := Nat.mul_le_mul_right z (show 2≤q by omega)
  rw [Nat.mul_comm q 8] at hi
  refine h.before.interp_top (by omega) (by decide : 0<2) (by omega : 0<2*q+1)
    (.inr (by omega)) (by omega) ?_ ?_ (by omega)
  · rw [Nat.succ_mul (2*q),Nat.mul_assoc];omega
  rw [Nat.succ_mul (2*q),Nat.mul_assoc,Nat.mul_assoc p q]
  omega

theorem Peak.interp_third (h : Peak p q z) (hz : 26≤z) (hp : 4≤p) :
    a z≤Q p (q*z)*a ((z+2)/3) := by
  have hq := h.pair.right.large
  have hv := Nat.mul_le_mul_left q (show z≤3*((z+2)/3) by omega)
  have hu := Nat.mul_lt_mul_of_pos_left (show 3*(3*((z+2)/3))<4*z by omega) (by omega : 0<q)
  have hh := Nat.mul_le_mul_right z (Nat.mul_le_mul_right q hp)
  refine h.before.interp_top (by omega) (by decide : 0<3) (by omega : 0<3*q)
    (.inl (by decide)) (by omega) ?_ ?_ (Nat.mul_pos (by omega) (by omega))
  · rwa [Nat.mul_comm 3 q,Nat.mul_assoc]
  rw [Nat.mul_comm 3 q,Nat.mul_assoc,Nat.mul_left_comm 3 q]
  rw [Nat.mul_left_comm q 4,←Nat.mul_assoc 4] at hu
  exact Nat.lt_of_lt_of_le hu hh

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_top
#print axioms A211384Rounding.Peak.interp_half
#print axioms A211384Rounding.Peak.interp_third
