import A211384Track22ActualSixHalfDrop

/-!
# An exact product below the midpoint when the quotient is flat
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.half_product (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1) :
    Q 2 (s-1)*a (s-1) = a (z-1)*stepTwo s + a (z-1)*(a (z-1)-3) := by
  have hv := (h.six_extra hp hz hu).2.1
  have hh := (h.six_half_span hp hz hu hf hs).1
  have hk := (h.six_minimal_band hp hz hu hf).2.1
  rw [quot,show 2*(s-1)=3*(z-1) by omega,←quot 3 (z-1),
    ←Nat.mul_add,Nat.mul_comm (a (z-1))]
  congr 1
  omega

theorem FirstTilt.half_flat_product (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (he : Q 2 s = Q 2 (s-1)) :
    Q 2 (s-1)*(a (s-1)-a (z-1)*(a s-a (s-1))) = a (z-1)*(a (z-1)-3) := by
  have ht := h.half_product hp hz hu hf hs
  have hw := flat_width he.symm
  change stepTwo s = _ at hw
  rw [hw,he,Nat.mul_left_comm (a (z-1))] at ht
  rw [Nat.mul_sub (Q 2 (s-1)) (a (s-1)),ht,Nat.add_sub_cancel_left]

theorem FirstTilt.half_unit_product (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hj : a s = a (s-1)+1) :
    Q 2 (s-1)*(a (s-1)-a (z-1)) = a (z-1)*(a (z-1)-3) := by
  have h' := h.half_flat_product hp hz hu hf hs (h.half_unit hp hz hu hf hs hj).1
  rwa [hj,Nat.add_sub_cancel_left,Nat.mul_one] at h'

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_product
#print axioms A211384Rounding.LastFall.FirstTilt.half_flat_product
#print axioms A211384Rounding.LastFall.FirstTilt.half_unit_product
