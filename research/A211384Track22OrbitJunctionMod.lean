import A211384Track22OrbitJunctionMiddle

/-!
# Congruences imposed by three consecutive steady rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_mod (hq : IsPrime q) (hr : 3≤q) (he : q=2*j+1)
    (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1) :
    Q 3 q%3=2 := by
  have hh := divides (Nat.dvd_mul_right 2 d)
  have hv := divides (by omega : 2∣q-1)
  rw [show a 2=3 by decide] at hh hv
  rw [hs,show 2*d-1=3*q by omega,←quot 3 q] at hh
  have h₀ : a q%3=1 := by rw [prime_step hq hr]; omega
  have h₁ : Q 3 q*a q%3=2 := by omega
  rwa [Nat.mul_mod,h₀,Nat.mul_one,Nat.mod_mod] at h₁

theorem orbit_junction_four (hq : IsPrime q) (hr : 3≤q) (hv : Q 3 q=Q 3 (q-1)) :
    4∣Q 3 q := by
  have hh := divides (Nat.dvd_mul_right 3 q)
  have hi := divides (Nat.dvd_mul_right 3 (q-1))
  rw [show a 3=4 by decide,←quot 3 q,prime_step hq hr,Nat.mul_succ] at hh
  rw [show a 3=4 by decide,←quot 3 (q-1),←hv] at hi
  omega

theorem orbit_junction_mod_half (hd : IsPrime d) (hj : 0<j) (hl : d=3*j+2)
    (hf : a d=a (3*j)+3) :
    a (3*j)%3=1 ∧ a (d-1)=a (3*j)+2 := by
  have hh := odd_prime_not_even hd (by omega : 3≤d)
  have hi := divides (by omega : 2∣d-1)
  rw [show a 2=3 by decide] at hi
  have he := prime_step hd (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_mod
#print axioms A211384Rounding.orbit_junction_four
#print axioms A211384Rounding.orbit_junction_mod_half
