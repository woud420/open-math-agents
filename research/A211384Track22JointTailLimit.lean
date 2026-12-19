import A211384Track22JointTailShrink

/-!
# Bounding the large prime quotient by a fixed power of the binary loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.tail_base (h : Peak 2 q z) (hb : Q 2 z≤b) : 3≤b := by
  have hv := Nat.mul_pos (by have := h.pair.right.large;omega : 0<q)
    (by have := h.base;omega : 0<z)
  have hl := joint_double hv
  rw [←quot 2 (q*z)] at hl
  have := Nat.le_of_mul_le_mul_right hl (positive hv)
  have := h.loss
  omega

theorem Peak.tail_limit_three (h : Peak 2 q (3*w)) (ho : ¬2∣3*w) (hb : Q 2 (3*w)≤b)
    (hs : JointSparse (3*w)) (hh : 6*w≤q)
    (hm : a (q*(3*w))≤b*modulus (q*(3*w))) :
    Q 3 q≤b^11 := by
  have hz := h.base
  have hw : 0<w := by omega
  have hb' := h.tail_base hb
  have hq := h.pair.right
  have he := h.before
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q 3] at he
  have hc := h.joint_all ho hb
  rw [Nat.mul_left_comm q 3] at hc hm
  have hv := offset_not_even (odd_prime_not_even hq (by omega)) ho
  rw [Nat.mul_left_comm q 3] at hv
  have hl := Nat.le_mul_of_pos_right q hw
  by_cases hk : Q 3 q<b^6
  · exact Nat.le_trans (Nat.le_of_lt hk) (Nat.pow_le_pow_right (by omega) (by decide))
  have ht := he.tail_uniform (by omega) threePrime hq (by omega) (by decide)
    hw (Nat.pow_pos (by omega : 0<b)) (he.tail_three (by omega) hv hs hc)
    (he.tail_three_step (by omega) hv hs hc)
    (by rw [←Nat.pow_add];exact Nat.le_of_not_lt hk) hm
  by_cases hi : 5≤w
  · exact tail_shrink (q_pos (by decide) (by omega)) (he.tail_square_three hh hi hc) ht
  exact Nat.le_trans (tail_small hb' (Nat.le_trans (bounded_transfer (p:=3) hw (Nat.le_refl _))
    (term_mono (by omega))) ht) (Nat.pow_le_pow_right (by omega) (by decide))

theorem Prior.tail_five_order (h : Prior (2*(5*(q*w)))) (hq : 10*w≤q)
    (hw : 0<w) (hb : 3≤b) (hc : JointLow b (5*(q*w)))
    (hg : b^11<Q 5 q) : b*Q 5 w*b^3<Q 5 q := by
  apply Nat.lt_of_not_ge
  intro hh
  by_cases hi : 8≤w
  · exact Nat.not_le_of_lt hg (tail_shrink (q_pos (by decide) (by omega))
      (h.tail_square_five hq hi hc) hh)
  exact Nat.not_le_of_lt hg (Nat.le_trans
    (tail_small hb (bounded_transfer hw (by omega)) hh)
    (Nat.pow_le_pow_right (by omega) (by decide)))

end A211384Rounding
#print axioms A211384Rounding.Peak.tail_base
#print axioms A211384Rounding.Peak.tail_limit_three
#print axioms A211384Rounding.Prior.tail_five_order
