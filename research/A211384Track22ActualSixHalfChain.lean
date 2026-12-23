import A211384Track22ActualSixHalfTerm

/-!
# The preceding odd quotient can gain at most one
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.odd_tight (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hj : (2*z-1).Prime) :
    Q 2 (3*z-2)=Q 2 (z-1) ∨ Q 2 (3*z-2)=Q 2 (z-1)+1 := by
  obtain ⟨hb,hh⟩ := h.odd_budget hp hz hu hf hj
  have hv := (h.six_extra hp hz hu).2.1
  have hw := h.six_binary_bound hz
  have hy := (h.six_minimal_band hp hz hu hf).2.1
  have ht := (h.six_lower_pair hp hz hu hf hj).2.1
  by_contra! hn
  have hx := Nat.mul_le_mul_right (a (3*z-3))
    (show 2 ≤ Q 2 (3*z-2)-Q 2 (z-1) by omega)
  have ha := Nat.mul_le_mul_right (a (z-1)) (show 3*Q 2 (z-1)+2 ≤ 2*Q 3 (z-1) by omega)
  rw [Nat.add_mul,Nat.mul_assoc 2,quot,show 3*(z-1)=3*z-3 by omega] at ha
  omega

theorem FirstTilt.odd_short (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hj : (2*z-1).Prime)
    (hb : Q 2 (3*z-2)=Q 2 (z-1)+1) :
    a (n-3)-a (n-4) + Q 2 (3*z-2)*(a (3*z-2)-a (3*z-3)) +
      Q 3 (z-1)*a (z-1) = 3*Q 2 (z-1)*a (z-1)+2*Q 2 z := by
  have hh := (h.odd_budget hp hz hu hf hj).2
  rw [show Q 2 (3*z-2)-Q 2 (z-1) = 1 by omega,Nat.one_mul] at hh
  rwa [quot,show 3*(z-1)=3*z-3 by omega]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_tight
#print axioms A211384Rounding.LastFall.FirstTilt.odd_short
