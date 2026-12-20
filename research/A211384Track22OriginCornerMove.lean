import A211384Track22OriginCornerCross

/-!
# Transfer through any one or two divisors of the complementary factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_row_move (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) (hz : 0<z)
    (he : j∣z) (hr : z=r*x) (hd : i∣x) :
    cornerRaw p q z i j∣lossDiv p q x*requirement p r (q*x) := by
  have hx := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  apply Nat.dvd_trans _ (corner_exchange_left hp hq hx hj hz (by rw [hr];exact Nat.dvd_mul_left ..)
    he hr)
  exact corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hx)) (positive (Nat.mul_pos hq hj)))
    (Nat.mul_dvd_mul_right (divides (Nat.mul_dvd_mul_left _ hd)) _) (Nat.dvd_refl _)

theorem corner_both_move (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) (hz : 0<z)
    (he : z=r*(s*w)) (hd : i∣s*w) (ht : j∣r*w) :
    cornerRaw p q z i j∣lossDiv p q (s*w)*lossDiv r p (q*w)*requirement r s (p*(q*w)) := by
  subst z
  have hr := Nat.pos_of_mul_pos_right hz
  have hs := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hz)
  have hw := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hz)
  apply Nat.dvd_trans _ (corner_cross hp hq hr hs hw)
  exact corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))
    (Nat.mul_pos (positive (Nat.mul_pos hp (Nat.mul_pos hs hw)))
      (positive (Nat.mul_pos hq (Nat.mul_pos hr hw))))
    (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left _ hd)) (divides (Nat.mul_dvd_mul_left _ ht)))
    (Nat.dvd_refl _)

theorem corner_take_two (hu : 0<u) (hl : u∣d*e) (hd : d∣v) :
    residual u v∣e :=
  (residual_spec hu).mpr (Nat.dvd_trans hl (by rw [Nat.mul_comm];exact Nat.mul_dvd_mul_left _ hd))

end A211384Rounding
#print axioms A211384Rounding.corner_row_move
#print axioms A211384Rounding.corner_both_move
#print axioms A211384Rounding.corner_take_two
