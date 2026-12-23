import A211384Track22ActualSixHalfPrime

/-!
# Eliminating large flat jumps by a bound at the lower midpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.half_flat_size (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (he : Q 2 s = Q 2 (s-1)) :
    2*a (z-1)*(a s-a (s-1)) < a (s-1) := by
  have hh := h.half_product hp hz hu hf hs
  have ht := h.six_half_span hp hz hu hf hs
  have hw := flat_width he.symm
  change stepTwo s = _ at hw
  have hv := Nat.mul_lt_mul_of_pos_left
    (show stepTwo s < a (z-1)-3 by omega) (positive (by omega : 0 < z-1))
  apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 (s-1))
  rw [hh,show Q 2 (s-1)*(2*a (z-1)*(a s-a (s-1))) =
    2*(a (z-1)*stepTwo s) by rw [hw,he];ac_rfl]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_flat_size
