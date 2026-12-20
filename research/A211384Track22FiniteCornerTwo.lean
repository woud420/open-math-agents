import A211384Track22FiniteCornerTriple

/-!
# An earlier modulus supported by two primes is too small
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_two (hp : IsPrime p) (hq : IsPrime q) (hl : p<q) (hx : 0<x)
    (hc : ¬ThreeDistinct (p*(q*x))) (hy : 6≤y) (he : p*(q*x)≤420*y) :
    8*(p*(q*x))*modulus (p*(q*x))≤a (231*y)*a (165*y)*a (105*y) := by
  have hp' := hp.large
  have hq' := hq.large
  have hu := Nat.mul_pos (by omega : 0<q) hx
  have hw := Nat.mul_pos (by omega : 0<p) hx
  have hm := Nat.le_of_dvd (pair_pos (by omega) (by omega) hx)
    (offset_cover_pair hp hq (by exact all_or_extra hp hq (by omega) hc))
  have h₁ := small_scale hu hp' (by omega : p*(q*x)≤2*(231*y))
  have h₂ := corner_third hw (by omega : 3≤q)
    (by rw [Nat.mul_left_comm];omega : q*(p*x)≤3*(165*y))
  have h₃ : 120*x≤a (105*y)*Nat.gcd (a (p*x)) (a (q*x)) := by
    have hh : x≤a x := by
      by_cases h : x=1
      · subst x;decide
      exact Nat.le_of_lt (above (by omega))
    have ha := term_mono (by omega : 18≤105*y)
    rw [show a 18=120 by decide] at ha
    exact Nat.mul_le_mul ha (Nat.le_trans hh (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (positive hw))
      (Nat.dvd_gcd (divides (Nat.dvd_mul_left ..)) (divides (Nat.dvd_mul_left ..)))))
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂)
    (Nat.le_refl (Nat.gcd (a (p*x)) (a (q*x))))
  have h₆ := Nat.le_of_eq (Nat.gcd_mul_lcm (a (p*x)) (a (q*x)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_left (a (q*x)) (positive hw))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<15)
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul h₃ hm)
    (Nat.le_refl (p*q*Nat.gcd (a (p*x)) (a (q*x))))
  unfold L at h₅
  rw [show 120=15*8 by decide] at h₅
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ ?_)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_left (a (105*y)*(p*q*Nat.gcd (a (p*x)) (a (q*x)))) h₆) ?_)
  rw [show 15=3*5 by decide]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a (105*y)) h₄) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.corner_two
