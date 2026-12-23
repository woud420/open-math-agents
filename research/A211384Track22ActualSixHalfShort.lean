import A211384Track22ActualSixHalfEarlier

/-!
# An exact small step test from the jump three places before the failure
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.half_gap (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) :
    (a (n-3)-a (n-4)) + Q 2 z * (a (3*z-2)-a (3*z-3)) =
      Q 2 z * (a (z-1)+2) + (Q 2 z-Q 2 (3*z-2))*a (3*z-2) := by
  have hn := h.six_eq
  obtain ⟨hb,hh⟩ := h.half_previous hp hz hu hf hs hi hj
  have ha := term_mono (show n-4 ≤ n-3 by omega)
  have ht := term_mono (show 3*z-3 ≤ 3*z-2 by omega)
  have hv := Nat.mul_le_mul_left (Q 2 z) ht
  have hx := Nat.mul_le_mul_right (a (3*z-2)) (show Q 2 (3*z-2) ≤ Q 2 z by omega)
  have hl : a (n-4)=Q 2 (3*z-2)*a (3*z-2) := by rw [quot];congr 1;omega
  rw [Nat.add_assoc, Nat.mul_add] at hb
  rw [Nat.sub_mul,Nat.mul_sub (Q 2 z) (a (3*z-2))]
  omega

theorem FirstTilt.half_descent (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) (hc : ¬ (3*z-2).Prime)
    (ht : Q 2 z * a (z-1) + (Q 2 z-Q 2 (3*z-2))*a (3*z-2) < a (n-3)-a (n-4)) :
    Earlier n := by
  have hn := h.six_eq
  have hh := h.half_gap hp hz hu hf hs hi hj
  rw [Nat.mul_add (Q 2 z) (a (z-1))] at hh
  have ha := strict_index (show 3*z-3 < 3*z-2 by omega)
  have hv : a (3*z-2)-a (3*z-3) < 2 := Nat.lt_of_mul_lt_mul_left
    (show Q 2 z*(a (3*z-2)-a (3*z-3)) < Q 2 z*2 by omega)
  exact ⟨3*z-2,by omega,by omega,hc,by omega,by omega,by
    rw [←a_eq,←a_eq,show 3*z-2-1=3*z-3 by omega];omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_gap
#print axioms A211384Rounding.LastFall.FirstTilt.half_descent
