import A211384Track22CofaceThirds

/-!
# A lower bound for the part outside two deletions at any jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.pair_price (h : Prior n) (hr : IsPrime r) (hs : 1<s) (hx : 0<x)
    (hn : r*(s*x)≤n) :
    modulus (r*(s*x))*G r s x ≤ a (r*(s*x)-1)*(C r s x*Q 3 x) := by
  rw [←face_pair_mul hr.large hs hx,Nat.mul_assoc,Nat.mul_left_comm (a ..)]
  exact Nat.mul_le_mul_left _ (h.pair_thirds hr hs hx hn)

theorem Prior.pair_amount (h : Prior n) (hr : IsPrime r) (hs : 1<s) (hx : 0<x)
    (hn : r*(s*x)≤n) (ha : b*a (r*(s*x)-1)<c*modulus (r*(s*x))) :
    b*G r s x<c*C r s x*Q 3 x := by
  have ht := Nat.gcd_pos_of_pos_left (Q s x) (q_pos (Nat.zero_lt_of_lt hr.large) hx)
  have hd := Nat.mul_lt_mul_of_pos_right ha ht
  rw [Nat.mul_assoc c] at hd
  have he := Nat.lt_of_lt_of_le hd (Nat.mul_le_mul_left _ (h.pair_price hr hs hx hn))
  rw [Nat.mul_comm b,Nat.mul_assoc,Nat.mul_left_comm c,←Nat.mul_assoc c] at he
  exact Nat.lt_of_mul_lt_mul_left he

theorem Prior.pair_iterations (h : Prior n) (hx : 1<x) (hn : r*(s*x)≤n)
    (hk : 3^k<r*s) : Q 3 x^k*a x≤a (r*(s*x)-1) := by
  have he := Nat.mul_lt_mul_of_pos_right hk (by omega : 0<x)
  rw [Nat.mul_assoc r] at he
  have hg := h.tri_repeat (by decide : 0<3) (by decide) hx (by decide : 0<1)
    (m:=k) (by rw [Nat.one_mul];exact Nat.lt_of_lt_of_le he hn)
  rw [Nat.one_mul] at hg
  exact Nat.le_trans hg (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.pair_price
#print axioms A211384Rounding.Prior.pair_amount
#print axioms A211384Rounding.Prior.pair_iterations
