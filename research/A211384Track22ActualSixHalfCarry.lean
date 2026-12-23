import A211384Track22ActualSixHalfWidth

/-!
# The midpoint quotient is small compared with the prime quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.half_compare (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hk : k*a (z-1) ≤ a (s-1)) :
    k*Q 2 (s-1)+3 ≤ 2*Q 2 z := by
  have ht := Nat.mul_le_mul_left (Q 2 (s-1)) hk
  rw [Nat.mul_left_comm,←Nat.mul_assoc,quot 2 (s-1),show 2*(s-1)=3*(z-1) by omega,
    ←quot 3 (z-1)] at ht
  have := Nat.le_of_mul_le_mul_right ht (positive (by omega : 0 < z-1))
  have := (h.six_extra hp hz hu).2.1
  omega

theorem FirstTilt.half_weak (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1) :
    3*Q 2 (s-1) < Q 2 z ∧ (225 ≤ z → 5*Q 2 (s-1) < Q 2 z) := by
  obtain ⟨h₁,h₂⟩ := h.half_large hp hz hu hs
  have hv := term_mono (Nat.sub_le z 1)
  have ht := h.half_compare hp hz hu hf hs (by omega : 6*a (z-1) ≤ a (s-1))
  refine ⟨by omega,?_⟩
  intro hh
  have hv' := h₂ hh
  have := h.half_compare hp hz hu hf hs (by omega : 10*a (z-1) ≤ a (s-1))
  omega

theorem FirstTilt.half_unit_bound (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hj : a s = a (s-1)+1) :
    5*Q 2 z+1 ≤ 3*a (z-1) ∧ (225 ≤ z → 9*Q 2 z+1 ≤ 5*a (z-1)) := by
  have hh := ((h.half_test_iff hp hz hu hf hs).mp hj).1
  obtain ⟨h₁,h₂⟩ := h.half_weak hp hz hu hf hs
  exact ⟨by omega,fun hx => by have := h₂ hx;omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_compare
#print axioms A211384Rounding.LastFall.FirstTilt.half_weak
#print axioms A211384Rounding.LastFall.FirstTilt.half_unit_bound
