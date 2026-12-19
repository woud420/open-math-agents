import A211384Track22DebtPitch

/-!
# Comparing a required multiplier with one earlier denominator before rounding
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem need_eq (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    requirement p q z = residual (Q p z) (K p (q*z)) := by
  rw [←residual_scale (q_pos (by omega : 0<p) hz)
    (Nat.mul_pos (positive hz) (positive (Nat.mul_pos hq hz))),
    ←Nat.mul_assoc,quot,Nat.mul_left_comm (K p (q*z)),pitch hp (Nat.mul_pos hq hz),
    requirement,Nat.mul_assoc p q]

theorem pitch_cross (hp : 1<p) (hq : 0<q) (hr : 1<r) (hx : 0<x) :
    Q p (q*x)∣K p (q*(r*x))*Q r (q*x) := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hq hx))
  rw [Nat.mul_assoc,quot,quot,Nat.mul_left_comm r q,
    pitch hp (Nat.mul_pos hq (Nat.mul_pos (by omega) hx)),
    Nat.mul_left_comm q r,Nat.mul_left_comm p r]
  exact in_modulus hr (Nat.mul_pos (by omega) (Nat.mul_pos hq hx))

theorem need_delete (hp : 1<p) (hq : 0<q) (hr : 1<r) (hx : 0<x) :
    requirement p q (r*x) ∣ Q r (p*x)*Q r (q*x)*lossDiv p q x := by
  have hv : 0<p := by omega
  have hu : 0<r*x := Nat.mul_pos (by omega) hx
  have hl : Q p x∣lossDiv p q x*Q p (q*x) :=
    (residual_spec (q_pos hv hx)).mp (Nat.dvd_refl _)
  have h₁ : Q p (r*x)∣Q r (p*x)*Q p x := by
    rw [←ratio_swap hx]
    exact Nat.dvd_mul_right ..
  rw [need_eq hp hq hu]
  apply (residual_spec (q_pos hv hu)).mpr
  have h₂ := Nat.dvd_trans hl (Nat.mul_dvd_mul_left (lossDiv p q x)
    (pitch_cross hp hq hr hx))
  apply Nat.dvd_trans h₁
  rw [Nat.mul_assoc (Q r (p*x)),Nat.mul_assoc (Q r (p*x)),
    Nat.mul_assoc (Q r (q*x)),Nat.mul_comm (Q r (q*x)),
    Nat.mul_assoc (lossDiv p q x)]
  exact Nat.mul_dvd_mul_left _ h₂

theorem need_flip (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    requirement p q z∣G p q z := by
  have hm (u v : Nat) (hu : 1<u) (hv : 0<v) :
      requirement u v z∣Q u z := by rw [need_eq hu hv hz];exact residual_dvd ..
  refine Nat.dvd_gcd (hm p q hp (by omega)) ?_
  rw [requirement,Nat.mul_comm p q,Nat.mul_comm (a (p*z))]
  exact hm q p hq (by omega)

end A211384Rounding
#print axioms A211384Rounding.need_eq
#print axioms A211384Rounding.pitch_cross
#print axioms A211384Rounding.need_delete
#print axioms A211384Rounding.need_flip
