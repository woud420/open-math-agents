import A211384Track22SpanPrime

/-!
# Every divisor of the prime predecessor has a low quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.prime_share (h : Peak p q z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : a (q*z)=modulus (q*z)) (hq : 3≤q)
    (hh : Q p z≤Q p (q-1)) :
    a q+a p≤Q p z := by
  have h₁ := h.prime_low hc ho he
  have h₂ := (h.prime_back hc ho he hq).1
  have h₃ := Nat.mul_le_mul_right (a q) (by omega : Q p q+1≤Q p z)
  rw [Nat.succ_mul] at h₃
  have h₄ := Nat.mul_le_mul_right (a (q-1)) hh
  have h₅ : Q p z*a q=Q p z*a (q-1)+Q p z := by
    rw [prime_step h.pair.right hq,Nat.mul_succ]
  omega

theorem Peak.predecessor_low (h : Peak p q z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : a (q*z)=modulus (q*z)) (hq : 3≤q)
    (hb : Q p z<a q+a p) (hx : 1<x) (hd : q-1=d*x) (hv : p≠2 ∨ ¬2∣d) :
    Q p x<Q p z := by
  have hp := h.pair.left.large
  have hz := h.base
  have hi := lt_index hz (by omega : 0<q)
  rw [Nat.mul_comm z q] at hi
  have hh := h.before.scale h.pair.left hx (by
    exact Nat.pos_of_mul_pos_right (by omega : 0<d*x)) hv (by
    rw [Nat.mul_assoc p q];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [←hd] at hh
  exact Nat.lt_of_le_of_lt hh (Nat.lt_of_not_ge fun hh=>
    Nat.not_le_of_lt hb (h.prime_share hc ho he hq hh))

theorem Peak.no_prime_successor (h : Peak p q z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : a (q*z)=modulus (q*z)) (hq : 3≤q)
    (hb : Q p z<a q+a p) (hv : p≠2 ∨ ¬2∣d) :
    q≠d*z+1 := by
  intro hd
  exact Nat.lt_irrefl _ (h.predecessor_low hc ho he hq hb h.base (by omega : q-1=d*z) hv)

end A211384Rounding
#print axioms A211384Rounding.Peak.prime_share
#print axioms A211384Rounding.Peak.predecessor_low
#print axioms A211384Rounding.Peak.no_prime_successor
