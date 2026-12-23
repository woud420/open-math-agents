import A211384Track22ActualSixHalfRule

/-!
# A descent interval determined by the original base and one earlier jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.half_jump_test (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) :
    a (3*z-2) = a (3*z-3)+1 ↔
      a (n-3)-a (n-4) = a (2*z) := by
  have hh := h.half_gap hp hz hu hf hs hi hj
  obtain ⟨_,ht⟩ := h.half_previous hp hz hu hf hs hi hj
  have hn := h.six_eq
  have ha := strict_index (show 2*z < 3*z-2 by omega)
  rcases ht with hl|hl
  · obtain ⟨_,hd,hk⟩ := h.half_low hp hz hu hf hs hi hj hl
    omega
  have hw := q_pos (by decide : 0 < 2) hp.pos
  rw [hl,Nat.sub_self,Nat.zero_mul,Nat.mul_add (Q 2 z) (a (z-1))] at hh
  rw [←quot 2 z,prime_step (prime_iff.mpr hp) (by omega),Nat.mul_add,Nat.mul_one]
  constructor
  · intro hj'
    rw [hj',Nat.add_sub_cancel_left,Nat.mul_one] at hh
    omega
  intro he
  have hv : Q 2 z*(a (3*z-2)-a (3*z-3)) = Q 2 z*1 := by omega
  have := Nat.eq_of_mul_eq_mul_left hw hv
  omega

theorem FirstTilt.half_jump_descent (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) (hc : ¬ (3*z-2).Prime)
    (hl : Q 2 z * a (z-1) < a (n-3)-a (n-4))
    (hh : a (n-3)-a (n-4) ≤ a (3*z-2)+2*Q 2 z) :
    Earlier n := by
  rcases (h.half_previous hp hz hu hf hs hi hj).2 with ht|ht
  · exact ((h.half_low hp hz hu hf hs hi hj ht).2.2.not_ge hh).elim
  exact h.half_descent hp hz hu hf hs hi hj hc
    (by rw [ht,Nat.sub_self,Nat.zero_mul,Nat.add_zero];exact hl)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_jump_test
#print axioms A211384Rounding.LastFall.FirstTilt.half_jump_descent
