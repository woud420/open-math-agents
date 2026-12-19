import A211384Track22FiniteEndSmallWide

/-!
# Bounding the obstruction for the three smallest primes
-/
namespace A211384Rounding

variable {p q r s x y n d f m u v w : Nat}

theorem Prior.small_235 (h : Prior n) (hx : 0<x) (hc : ThreePrimesOnly 2 3 5 x)
    (hd : 2*(3*(5*x))≤2*u) (he : 5*(2*(3*(5*x)))≤6*v) (hn : v<n)
    (ht : 2869≤2*(3*(5*x))) :
    2*(3*(5*x))*modulus (2*(3*(5*x)))≤a u*a v := by
  have hw := small_mod_three twoPrime threePrime fivePrime hx hc
  have hh := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<4*x)
    (.inr (by decide)) (by omega)
  have hv := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*(3*x)≤2*(4*x)))
      (term_mono (by omega : 2*(5*x)≤3*(4*x))))
    (Nat.le_trans hh (Nat.mul_le_mul (term_mono (by omega : 2*(3*(4*x))≤v))
      (term_mono (by omega : 4*x≤5*x))))
  have hu := h.small_21 (by omega : 40≤3*x) (by omega)
  rw [Nat.mul_comm (2*(3*(5*x)))]
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*x))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (by omega : 2*(3*(5*x))≤a (3*x))))
  rw [Nat.mul_assoc (a (3*(5*x)))] at hw
  rw [Nat.mul_assoc (a u)]
  exact Nat.le_trans hw (Nat.mul_le_mul (term_mono (by omega)) hv)

theorem Prior.small_early (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (ht : 2869≤p*(q*(r*x)))
    (hl : p=2 ∨ p=3) (hf : q≤7) :
    p*(q*(r*x))*modulus (p*(q*(r*x)))≤a u*a v := by
  by_cases hh : p≠2 ∨ q≠3 ∨ r≠5
  · have hw := h.small_mod_low hp hq hr hx hi hj hc hd he hn hl hh
    have hv := Nat.mul_le_mul_right (r*x) (Nat.mul_le_mul (by omega : p≤3) hf)
    rw [Nat.mul_assoc] at hv
    have hz := Nat.mul_le_mul_right (r*x) (Nat.mul_le_mul hp.large hq.large)
    rw [Nat.mul_assoc p] at hz
    have hu := h.small_21 (by omega : 40≤r*x) (by omega)
    rw [Nat.mul_comm (p*(q*(r*x)))]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : p*(q*(r*x))≤a (r*x))) hw
  have hp' : p=2 := by omega
  have hq' : q=3 := by omega
  have hr' : r=5 := by omega
  subst p q r
  exact h.small_235 hx hc hd he hn ht

end A211384Rounding
#print axioms A211384Rounding.Prior.small_235
#print axioms A211384Rounding.Prior.small_early
