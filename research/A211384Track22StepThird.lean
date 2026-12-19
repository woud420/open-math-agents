import A211384Track22StepDouble

/-!
# A multiple of three in the gain at an exact double
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem step_three_dvd (hz : 3≤z) (hx : a z=2*a (z-1)) :
    3∣a (z-1) := by
  by_cases ho : 2∣z
  · have := divides ho
    rw [show a 2=3 by decide,hx] at this
    omega
  have := divides (by omega : 2∣z-1)
  rwa [show a 2=3 by decide] at this

theorem step_prime_term (hp : IsPrime p) (hl : 3≤p) : ¬3∣a p := by
  have ho := odd_prime_not_even hp hl
  have := divides (by omega : 2∣p-1)
  rw [show a 2=3 by decide] at this
  rw [prime_step hp hl]
  omega

theorem step_third (hp : IsPrime p) (hl : 3≤p) (hz : 3≤z)
    (hx : a z=2*a (z-1)) (hh : 2*a (p*z-1)<a (p*z)) :
    2*a (p*(z-1))+3*a p≤a (p*z) := by
  have hm := term_mono (prev_index hp.large (by omega : 1<z))
  have hd := Nat.dvd_sub (divides (Nat.dvd_mul_right p z))
    (Nat.dvd_trans (divides (Nat.dvd_mul_right p (z-1))) (Nat.dvd_mul_left _ 2))
  have hg := step_three_dvd hz hx
  have hu : 3∣a (p*z)-2*a (p*(z-1)) := by
    apply Nat.dvd_sub
    · exact Nat.dvd_trans (by omega : 3∣a z) (divides (Nat.dvd_mul_left ..))
    exact Nat.dvd_trans (Nat.dvd_trans hg (divides (Nat.dvd_mul_left ..))) (Nat.dvd_mul_left ..)
  have hv := (threePrime.coprime_of_not_dvd (step_prime_term hp hl)).mul_dvd_of_dvd_of_dvd hu hd
  have := Nat.le_of_dvd (by omega : 0<a (p*z)-2*a (p*(z-1))) hv
  omega

end A211384Rounding
#print axioms A211384Rounding.step_three_dvd
#print axioms A211384Rounding.step_prime_term
#print axioms A211384Rounding.step_third
