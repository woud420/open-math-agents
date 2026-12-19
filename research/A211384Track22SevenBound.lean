import A211384Track22SevenSmall

/-!
# The smaller prime in a large jump at 7qr may be taken arbitrarily large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem cancel_cubic (hx : 0<x) (hh : x^3≤d*(y*y)) (hu : y≤b*x) :
    x≤d*(b*b) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hx hx)
  rw [Nat.mul_assoc d]
  have hi := Nat.le_trans hh (Nat.mul_le_mul_left d (Nat.mul_le_mul hu hu))
  rw [Nat.mul_mul_mul_comm b x,show x^3=x*(x*x) by rw [Nat.pow_succ',Nat.pow_two]] at hi
  exact hi

theorem AboveTwo.small_q (hg : AboveTwo) (b w : Nat) :
    ∃ t, ∀ n q r, Prior n → IsPrime q → IsPrime r → 7<q → q<r → q≤w →
      2*(7*(q*r))<n → Q 2 (7*(q*r))≤b → a (7*(q*r))≤b*modulus (7*(q*r)) →
      r<t := by
  let B := b*a (7*w)
  obtain ⟨t,ht⟩ := hg.quotients (by decide : 3≤7) (b^5*(B*B))
  refine ⟨t+20,?_⟩
  intro n q r h hq hr hh hl hw hn hc hm
  apply Nat.lt_of_not_ge
  intro he
  obtain ⟨_,h₂,_,_⟩ := odd_grid_low h sevenPrime hq hr (by decide) (by omega) hl hn hc
  have ha := h.cubic_seven (by omega) hq hh hn h₂ hc
  have hb := three_upper sevenPrime hq hr hm
  rw [←Nat.mul_assoc] at hb
  have hu : Q 7 (q*r)≤B*Q 7 r := Nat.le_trans hb
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b (bounded_transfer (by omega) hw)))
  exact Nat.not_le_of_lt (ht r (by omega)) (cancel_cubic (q_pos (by decide) (by omega)) ha hu)

end A211384Rounding
#print axioms A211384Rounding.cancel_cubic
#print axioms A211384Rounding.AboveTwo.small_q
