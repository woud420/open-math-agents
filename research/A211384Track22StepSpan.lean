import A211384Track22StepTie

/-!
# Each tied quotient more than doubles across its preceding block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.step_span (h : Prior n) (hs : IsPrime t)
    (hx : 1<x) (hn : r*(t*x)<n) (he : Q r (t*x)=Q r x)
    (hh : 2*a (r*(t*x)-1)<a (r*(t*x))) {j : Nat} (hj : 0<j) (hl : j<r)
    (ho : ¬2∣j ∨ ¬2∣t) : 2*a (j*x)<a (r*x) := by
  have hb := hs.large
  have hi := Nat.mul_lt_mul_of_pos_right hl (Nat.mul_pos (by omega : 0<t) (by omega : 0<x))
  have hv := h.row hj (by omega) hx ho (by omega : j*(t*x)<n)
  have hu := Nat.mul_le_mul_right (a (t*x)) hv
  rw [quot] at hu
  have ha := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (Nat.le_trans hu (term_mono (by omega)))) hh
  rw [←quot r (t*x),he,←Nat.mul_assoc] at ha
  have hk := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right ha) (positive (by omega : 0<x))
  rwa [Nat.mul_assoc,quot,quot] at hk

theorem Prior.step_neighbor (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hx : 1<x) (hn : r*(t*x)<n) (he : Q r (t*x)=Q r x)
    (hh : 2*a (r*(t*x)-1)<a (r*(t*x))) (ho : t≠2) :
    2*a ((r-1)*x)<a (r*x) := by
  exact h.step_span hs hx hn he hh (j:=r-1) (by have := hr.large;omega) (by have := hr.large;omega)
    (.inr (odd_prime_not_even hs (by have := hs.large;omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.step_span
#print axioms A211384Rounding.Prior.step_neighbor
