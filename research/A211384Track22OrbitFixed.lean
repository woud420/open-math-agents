import A211384Track22OrbitOne

/-!
# Every earlier quotient that fits is smaller than the exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_fixed (h : Peak p q (r*x)) (hr : 0<r) (hc : 0<c)
    (hd : 1<d) (hp : c*r<p) (hq : 2*c*(p*(r*x)+d)≤(p-c*r)*(q*(r*x))) :
    Q c d*a (r*x)<a (p*x) := by
  have hz := h.base
  have hi := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have he := Nat.le_mul_of_pos_left r hc
  have ht := Nat.mul_lt_mul_of_pos_right (by omega : r<p) hi
  apply h.orbit_one (by omega : 1<p*x) hr (by rw [Nat.mul_left_comm];exact Nat.le_refl _) hc hd hp
  rwa [Nat.mul_left_comm r p]

theorem Peak.orbit_fixed_factor (h : Peak p q (r*x)) (hr : 0<r) (hc : 0<c)
    (hd : 1<d) (hp : c*r<p) (hq : 2*c*(p*(r*x)+d)≤(p-c*r)*(q*(r*x))) :
    Q c d<cofaceFree p (r*x) x := by
  have hz := h.base
  have ht := Nat.le_of_dvd (positive (by omega : 0<r*x))
    (Nat.gcd_dvd_right (a (p*x)) (a (r*x)))
  have hi := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) (h.orbit_fixed hr hc hd hp hq)
  suffices h₁ : Q c d*Nat.gcd (a (p*x)) (a (r*x)) <
      cofaceFree p (r*x) x*Nat.gcd (a (p*x)) (a (r*x)) from Nat.lt_of_mul_lt_mul_right h₁
  rwa [cofaceFree,residual_mul]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_fixed
#print axioms A211384Rounding.Peak.orbit_fixed_factor
