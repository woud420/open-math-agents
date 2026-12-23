import A211384Track22ActualSixHalfChain

/-!
# The flat quotient requires a large jump even at a composite midpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.odd_large (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hj : (2*z-1).Prime)
    (hb : Q 2 (3*z-2)=Q 2 (z-1)) :
    a (3*z-2)+2*Q 2 z < a (n-3)-a (n-4) := by
  have hh := (h.odd_budget hp hz hu hf hj).2
  rw [hb,Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.mul_assoc 3] at hh
  have ht := (h.six_minimal_rise hp hz hu hf).2.1
  have hm := strict_index (show 3*z-2 < 3*z-1 by omega)
  have hx := strict_index (show 3*z-3 < 3*z-2 by omega)
  have hy := h.six_minimal_band hp hz hu hf
  have hc := h.six_lower_pair hp hz hu hf hj
  have hv := (h.six_extra hp hz hu).2.1
  have hw := h.six_binary_bound hz
  have ha := Nat.mul_le_mul_left (Q 2 (z-1))
    (show a (3*z-2)-a (3*z-3)+12 ≤ a (z-1) by omega)
  rw [Nat.mul_add,Nat.mul_comm (Q 2 (z-1)) 12] at ha
  have he := Nat.mul_le_mul_right (a (z-1))
    (show Q 3 (z-1) ≤ 2*Q 2 (z-1)+1 by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2,quot,show 3*(z-1)=3*z-3 by omega] at he
  omega

theorem FirstTilt.odd_small (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hj : (2*z-1).Prime)
    (hb : Q 2 (3*z-2)=Q 2 (z-1)+1)
    (ht : Q 2 (z-1)+2=Q 2 z) :
    a (n-3)-a (n-4) < Q 2 z*a (z-1) := by
  have hh := h.odd_short hp hz hu hf hj hb
  have hv := (h.six_extra hp hz hu).2.1
  have hy := (h.six_minimal_band hp hz hu hf).2.1
  have hw := h.six_binary_bound hz
  have he := congrArg (· * a (z-1))
    (show 3*Q 2 (z-1)+3=Q 2 z+Q 3 (z-1) by omega)
  rw [Nat.add_mul,Nat.add_mul] at he
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_large
#print axioms A211384Rounding.LastFall.FirstTilt.odd_small
