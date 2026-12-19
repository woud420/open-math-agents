import A211384Track22RidgeBelow

/-!
# Making the extra term small by exchanging a prime divisor of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.ridge_origin (h : Peak p q z) (ho : p≠2 ∨ ¬2∣z) :
    a (p*q)≤Q p z*a q := by
  have hh := (show Peak p q (z*1) by rwa [Nat.mul_one]).joint_project h.base ho (by decide)
  rw [Nat.mul_one,Nat.mul_one] at hh
  rw [←quot p q]
  exact Nat.mul_le_mul_right _ hh

theorem ridge_width {U V T G : Nat}
    (ha : G≤2*T) (hb : V*w≤y) (he : x*m≤k*y)
    (hl : T*(k*(2*y))<G*(U*V*w+x)) (hm : 0<m) :
    (m-1)*k<m*U := by
  have hh := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_right _ ha)
  rw [show T*(k*(2*y))=2*T*(k*y) by ac_rfl,Nat.mul_assoc U] at hh
  have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hh) hm
  rw [Nat.add_mul,Nat.mul_right_comm k,Nat.mul_right_comm U,Nat.mul_comm k m,
    Nat.mul_comm U m] at hi
  have hh' := Nat.mul_le_mul_left (m*U) hb
  apply Nat.lt_of_mul_lt_mul_right (a:=y)
  rw [Nat.sub_mul,Nat.one_mul,Nat.sub_mul]
  have := Nat.le_mul_of_pos_left (k*y) hm
  rw [←Nat.mul_assoc] at this
  omega

theorem Peak.ridge_width (h : Peak p q z) (hz : 3≤z)
    (ho : p≠2 ∨ ¬2∣z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    (z-2)*Q p z<(z-1)*Q p (z-1) := by
  have hc := h.crossing hz
  have hq := hc.hq
  have hh := (Test.oneSided_previous hs (pitch_pos hc.hp (by omega))
    (pitch_pos hc.hq (by omega)) hc.left_positive hb hf hc.valid).1
  simp only [test] at hh
  rw [←reset_quotient (hc.ridge_reset hb hs hf).1] at hh
  have hv := term_mono (prev_index hq (by omega : 1<z))
  have hu := Nat.le_trans (growth.scale (by omega : 0<q) (z-1))
    (by rw [Nat.mul_comm _ q];exact hv)
  have ha := Nat.le_trans (Nat.mul_le_mul_right (z-1) (h.ridge_origin ho))
    (by rw [Nat.mul_right_comm, Nat.mul_assoc];exact Nat.mul_le_mul_left _ hu :
      Q p z*a q*(z-1) ≤ Q p z*a (q*z-1))
  rw [show z-2=z-1-1 by omega]
  exact A211384Rounding.ridge_width hc.joint_half (by rw [quot];exact hv) ha hh (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.ridge_origin
#print axioms A211384Rounding.ridge_width
#print axioms A211384Rounding.Peak.ridge_width
