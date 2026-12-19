import A211384Track22JointTailSemi

/-!
# Removing the cofactor from the bound by transferring it to the largest prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem tail_shrink (hq : 0<q)
    (hl : w*w≤b^3*q) (hu : q≤b*w*b^3) : q≤b^11 := by
  have ht := Nat.mul_le_mul hu hu
  rw [Nat.mul_mul_mul_comm (b*w),Nat.mul_mul_mul_comm b w] at ht
  have hh := Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))
  apply Nat.le_of_mul_le_mul_right _ hq
  rw [show 11=2+3+(3+3) by decide,Nat.pow_add,Nat.pow_add b 2,Nat.pow_add b 3,Nat.pow_two]
  exact Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))

theorem tail_small (hb : 3≤b) (hw : w≤a (5*7)) (hu : q≤b*w*b^3) : q≤b^10 := by
  have ht : a (5*7)≤3^6 := by decide +kernel
  have hh := Nat.le_trans hw (Nat.le_trans ht (Nat.pow_le_pow_left hb _))
  apply Nat.le_trans hu
  rw [show 10=1+6+3 by decide,Nat.pow_add,Nat.pow_add b 1,Nat.pow_one]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)

theorem Prior.tail_square_three (h : Prior (2*(3*(q*w)))) (hq : 6*w≤q) (hw : 5≤w)
    (hc : JointLow b (3*(q*w))) : Q 3 w*Q 3 w≤b^3*Q 3 q := by
  have hm := lt_index (by omega : 1<w) (by omega : 0<q)
  rw [Nat.mul_comm w q] at hm
  have ha := hc w (by omega) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)
  have hb := hc (3*q) (by omega) (Nat.mul_dvd_mul_left 3 (Nat.dvd_mul_right ..))
  obtain ⟨u,v,k,m,hu,hv,hk,hm',ho,ho',hl,hl',hy,hy',ha',ha'',ha'''⟩ :=
    windows_wide hw (.inl hq)
  exact h.tail_transfer (by omega) (by omega) ha hb hu hv hk hm' ho ho'
    hl hl' hy hy' ha' ha'' ha''' (by omega)

theorem tail_fits_big (hw : 8≤w) (hq : 10*w≤q) : fits_five w q := by
  obtain ⟨m,hm,hu,hl⟩ := ceil_mul (by omega : 0<2*w) (by omega : 0<q)
  have hi := Nat.mul_le_mul_left m hw
  rw [Nat.mul_comm m 8] at hi
  rw [Nat.mul_left_comm m 2] at hl
  exact fits_of_m hm (by omega) hu (by omega) (by omega)

theorem Prior.tail_square_five (h : Prior (2*(5*(q*w)))) (hq : 10*w≤q) (hw : 8≤w)
    (hc : JointLow b (5*(q*w))) : Q 5 w*Q 5 w≤b^3*Q 5 q := by
  have hm := lt_index (by omega : 1<w) (by omega : 0<q)
  rw [Nat.mul_comm w q] at hm
  have ha := hc w (by omega) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)
  have hb := hc (5*q) (by omega) (Nat.mul_dvd_mul_left 5 (Nat.dvd_mul_right ..))
  exact h.five_transfer (by omega) (by omega) (by omega) ha hb (tail_fits_big hw hq)

end A211384Rounding
#print axioms A211384Rounding.tail_shrink
#print axioms A211384Rounding.tail_small
#print axioms A211384Rounding.Prior.tail_square_three
#print axioms A211384Rounding.Prior.tail_square_five
