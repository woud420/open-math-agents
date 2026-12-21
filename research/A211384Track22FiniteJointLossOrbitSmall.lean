import A211384Track22FiniteJointLossOrbitDescent

/-!
# The largest factor for a small least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_primes (hp : IsPrime p) (hl : 5≤p) :
    p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ 37≤p := by
  have ho := odd_prime_not_even hp (by omega)
  have h₃ : ¬3∣p := fun hd=>by have := hp.factors 3 hd;omega
  have h₅ : 5∣p → p=5 := fun hd=>by have := hp.factors 5 hd;omega
  have ha : p≠25 := fun he=>by rw [he] at hp; exact (by decide : ¬Nat.Prime 25) (prime_iff.mp hp)
  have hb : p≠27 := fun he=>by rw [he] at hp; exact (by decide : ¬Nat.Prime 27) (prime_iff.mp hp)
  have hc : p≠33 := fun he=>by rw [he] at hp; exact (by decide : ¬Nat.Prime 33) (prime_iff.mp hp)
  have hd : p≠35 := fun he=>by rw [he] at hp; exact (by decide : ¬Nat.Prime 35) (prime_iff.mp hp)
  omega

theorem joint_orbit_last (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hu : IsPrime u) (hv : IsPrime v)
    (hl : 5≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu' : t<u) (hv' : u<v)
    (ha : p<19) : 2*p+3≤v := by
  have h₁ := joint_orbit_primes hp hl
  have h₂ := joint_orbit_primes hr (by omega)
  have h₃ := joint_orbit_primes hs (by omega)
  have h₄ := joint_orbit_primes ht (by omega)
  have h₅ := joint_orbit_primes hu (by omega)
  have h₆ := joint_orbit_primes hv (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_primes
#print axioms A211384Rounding.joint_orbit_last
