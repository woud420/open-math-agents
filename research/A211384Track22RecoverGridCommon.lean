import A211384Track22RecoverGridChoice

/-!
# Limits on common divisors at every earlier factor of the two endpoints
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem residual_below (ht : 0 < t) (hp : 0 < p) (he : u*t = x) :
    residual (Q p t) (Q u t) ∣ Q p x := by
  rw [←he,residual_spec (q_pos hp ht),ratio_swap ht]
  exact Nat.dvd_mul_left ..

theorem small_common (hk : k ∣ r) (hl : l ∣ v) (hd : r < v) (ht : v-r < b) :
    Nat.gcd k l ∣ v-r ∧ Nat.gcd k l < b := by
  have hh := Nat.dvd_sub ((Nat.gcd_dvd_right k l).trans hl)
    ((Nat.gcd_dvd_left k l).trans hk)
  exact ⟨hh,(Nat.le_of_dvd (by omega) hh).trans_lt ht⟩

theorem FirstTilt.below_grid (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hq : q ≤ z) (hm : modulus y ≤ b*a q)
    (hk : k ∣ Q 2 y) (hl : l ∣ Q 2 x) (hx : x=z ∨ x=y-1) :
    Nat.gcd k l ∣ Q 2 x-Q 2 y ∧ Nat.gcd k l < b := by
  obtain ⟨_,hd,hj,_⟩ := h.binary hy
  have hh := (h.full_charge hy hq hm).1
  rcases hx with rfl|rfl <;> exact small_common hk hl (by omega) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.residual_below
#print axioms A211384Rounding.LastFall.small_common
#print axioms A211384Rounding.LastFall.FirstTilt.below_grid
