import A211384Track22InterpSide

/-!
# Loss constraints on the base and on the opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.interp_side (h : Prior (2*(r*(s*x)))) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hx : r≤x) (ho : 3≤r ∨ 13≤s) :
    G r s x ^ 2 * a (r*(s*x)) ≤ H r s x ^ 2 * (Q 2 (r*(s*x))*a (r*(s*x)-1)) := by
  have hp := hr.large
  by_cases hi : 3≤r
  · obtain ⟨d,hd,h₁,h₂⟩ := h.interp_odd hr hs hi hl hx
    exact interp_side_jump hp hs.large (by omega) hd h₁ h₂
  have hh : r=2 := by omega
  subst r
  obtain ⟨d,hd,h₁,h₂⟩ := h.interp_two (odd_prime_not_even hs (by omega)) (by omega) hx
  exact interp_side_jump hp hs.large (by omega) hd h₁ h₂

theorem Peak.side_ratio (h : Peak 2 q (r*(s*x))) (hr : IsPrime r) (ht : IsPrime s)
    (hl : r<s) (hx : r≤q*x) (ho : 3≤r ∨ 13≤s)
    (hz : 3≤r*(s*x)) (hb : 0<b)
    (hs : (test 2 q (r*(s*x))).oneSided b)
    (hf : (test 2 q (r*(s*x))).fits b) :
    G r s (q*x)^2 * Q 2 (r*(s*x)) < H r s (q*x)^2 * Q 2 (q*(r*(s*x)))^2 := by
  have hh := h.before
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q r,Nat.mul_left_comm q s] at hh
  have hu := hh.interp_side hr ht hl hx ho
  rw [Nat.mul_left_comm s q,Nat.mul_left_comm r q] at hu
  have hp := hr.large
  exact interp_side_aux ((h.crossing hz).edge_value hb hs hf) hu
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))))

theorem Peak.side_ratio_at_base (h : Peak 2 q (r*(s*x))) (hr : IsPrime r) (ht : IsPrime s)
    (hl : r<s) (hx : r≤x) (ho : 3≤r ∨ 13≤s)
    (hz : 3≤r*(s*x)) (hb : 0<b)
    (hs : (test 2 q (r*(s*x))).oneSided b)
    (hf : (test 2 q (r*(s*x))).fits b) :
    G r s x ^ 2 * a (r*(s*x)) ≤ H r s x ^ 2 * (Q 2 (r*(s*x))*a (r*(s*x)-1)) ∧
    G r s (q*x)^2 * Q 2 (r*(s*x)) < H r s (q*x)^2 * Q 2 (q*(r*(s*x)))^2 := by
  have hq := h.pair.right.large
  have hm := lt_index hq (by omega : 0<2*(r*(s*x)))
  rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q] at hm
  have hu : Prior (2*(r*(s*x))) := fun p q t hk hy hn=>h.before p q t hk hy (Nat.lt_trans hn hm)
  exact ⟨hu.interp_side hr ht hl hx ho,h.side_ratio hr ht hl
    (Nat.le_trans hx (Nat.le_mul_of_pos_left _ (by omega))) ho hz hb hs hf⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_side
#print axioms A211384Rounding.Peak.side_ratio
#print axioms A211384Rounding.Peak.side_ratio_at_base
