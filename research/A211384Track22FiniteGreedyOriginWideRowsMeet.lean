import A211384Track22FiniteGreedyOriginWideRowsPack

/-!
# Controlling pair and triple intersections using least common multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_row_intersection (hr : r∣n) (hs : s∣n) (hd : d∣n/r) (he : d∣n/s)
    (_hn : 0<n) :
    Nat.lcm r s*d∣n := by
  have h₁ := (Nat.dvd_div_iff_mul_dvd hr).mp hd
  have h₂ := (Nat.dvd_div_iff_mul_dvd hs).mp he
  have h₃ := Nat.dvd_trans (Nat.dvd_mul_left d r) h₁
  rw [Nat.mul_comm r] at h₁
  rw [Nat.mul_comm s] at h₂
  rw [Nat.mul_comm (Nat.lcm r s)]
  exact (Nat.dvd_div_iff_mul_dvd h₃).mp (Nat.lcm_dvd
    ((Nat.dvd_div_iff_mul_dvd h₃).mpr h₁) ((Nat.dvd_div_iff_mul_dvd h₃).mpr h₂))

theorem origin_row_pair (hn : 0<p*p*z) (hr : r∣z) (hs : s∣z)
    (hl : p*p<u*Nat.lcm r s) (hu : u≤z/Nat.lcm r s) :
    Nat.gcd (p*p*z/r) (p*p*z/s)≤u*(z-1) := by
  have hd := origin_row_intersection (Nat.dvd_mul_left_of_dvd hr (p*p))
    (Nat.dvd_mul_left_of_dvd hs (p*p)) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hn
  have he := (Nat.dvd_div_iff_mul_dvd (Nat.dvd_mul_left_of_dvd (Nat.lcm_dvd hr hs) (p*p))).mpr hd
  have hv := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_mul_left_of_dvd (Nat.lcm_dvd hr hs) (p*p)))
    (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hl))
  apply le_trans (Nat.le_of_dvd hv he)
  rw [Nat.mul_div_assoc _ (Nat.lcm_dvd hr hs)]
  have h₁ := Nat.mul_le_mul_right (z/Nat.lcm r s) (show p*p+1≤u*Nat.lcm r s by omega)
  rw [Nat.succ_mul,Nat.mul_assoc u,Nat.mul_div_cancel' (Nat.lcm_dvd hr hs)] at h₁
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem origin_row_triple (hn : 0<p*p*z) (hr : r∣z) (hs : s∣z) (ht : t∣z)
    (hl : p*p<Nat.lcm (Nat.lcm r s) t) :
    Nat.gcd (Nat.gcd (p*p*z/r) (p*p*z/s)) (p*p*z/t)<z := by
  have h₁ := origin_row_intersection (Nat.dvd_mul_left_of_dvd hr (p*p))
    (Nat.dvd_mul_left_of_dvd hs (p*p)) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hn
  have h₂ := Nat.dvd_mul_left_of_dvd (Nat.lcm_dvd hr hs) (p*p)
  have h₃ := (Nat.dvd_div_iff_mul_dvd h₂).mpr h₁
  have h₄ := origin_row_intersection h₂ (Nat.dvd_mul_left_of_dvd ht (p*p))
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) h₃) (Nat.gcd_dvd_right ..) hn
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_of_dvd hn h₄)
    (Nat.mul_lt_mul_of_pos_right hl (Nat.pos_of_mul_pos_left hn)))

end A211384Rounding
#print axioms A211384Rounding.origin_row_intersection
#print axioms A211384Rounding.origin_row_pair
#print axioms A211384Rounding.origin_row_triple
