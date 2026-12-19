import A211384Track22FiniteLaneLow

/-!
# A weighted modulus estimate for exactly three distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.lane_235 (h : Prior n) (hx : 0<x) (hc : ThreePrimesOnly 2 3 5 x)
    (hd : 2*(3*(5*x))≤2*u) (he : 5*(2*(3*(5*x)))≤6*v) (hn : v<n)
    (ht : (648*(b+1))^3≤2*(3*(5*x))) :
    b*(2*(3*(5*x)))*modulus (2*(3*(5*x)))≤a u*a v := by
  have hw := small_mod_three twoPrime threePrime fivePrime hx hc
  have hh := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<4*x)
    (.inr (by decide)) (by omega)
  have hv := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*(3*x)≤2*(4*x)))
      (term_mono (by omega : 2*(5*x)≤3*(4*x))))
    (Nat.le_trans hh (Nat.mul_le_mul (term_mono (by omega : 2*(3*(4*x))≤v))
      (term_mono (by omega : 4*x≤5*x))))
  have hy : 2≤x := by
    have hh'' := Nat.pow_le_pow_left (by omega : 648≤648*(b+1)) 3
    rw [show (648:Nat)^3=272097792 by decide] at hh''
    omega
  have hh'' := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 5≤3*x) (by omega : 2≤3*x))
    (Nat.le_refl (3*x))
  have hu := h.lane_pay (by omega : 2*(3*(5*x))≤3*x*(3*x)*(3*x)) ht (by omega)
  rw [Nat.mul_comm (b*_)]
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*x))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    hu))
  rw [Nat.mul_assoc (a (3*(5*x)))] at hw
  rw [Nat.mul_assoc (a u)]
  exact Nat.le_trans hw (Nat.mul_le_mul (term_mono (by omega)) hv)

theorem Prior.lane_exact_three (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (ht : (648*(b+1))^3≤p*(q*(r*x))) :
    b*(p*(q*(r*x)))*modulus (p*(q*(r*x)))≤a u*a v := by
  by_cases hh : p=2 ∧ q=3 ∧ r=5
  · obtain ⟨rfl,rfl,rfl⟩ := hh
    exact h.lane_235 hx hc hd he hn ht
  have hp' := hp.large
  have hm : modulus (p*(q*(r*x)))*a (r*x)≤a u*a v := by
    by_cases hl : 5≤p
    · have ha := Nat.mul_le_mul_right (q*(r*x)) hl
      exact h.small_mod_high hp hq hr hx hi hj hc (by omega) he hn hl
    have h₄ : p≠4 := by intro ht;subst p;have := hp.factors 2 (by decide);omega
    exact h.small_mod_low hp hq hr hx hi hj hc hd he hn (by omega) (by omega)
  have hu := Nat.le_mul_of_pos_right r hx
  have hv := Nat.mul_le_mul (by omega : p≤r*x)
    (Nat.mul_le_mul_right (r*x) (by omega : q≤r*x))
  rw [←Nat.mul_assoc (r*x)] at hv
  have hy := Nat.mul_le_mul_right (r*x) (Nat.mul_le_mul hp.large hq.large)
  rw [Nat.mul_assoc p] at hy
  rw [Nat.mul_comm (b*_)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.lane_pay hv ht (by omega))) hm

end A211384Rounding
#print axioms A211384Rounding.Prior.lane_235
#print axioms A211384Rounding.Prior.lane_exact_three
