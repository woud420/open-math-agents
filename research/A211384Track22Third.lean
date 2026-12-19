import A211384Track22OddCost

/-!
# A tripling comparison at a rounded third of a prime multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.third_cost (h : Prior n) (hy : 4*(q*x)<n) (hq : 9≤q*x)
    (ht : 3*t≤q*x+2) (ht' : q*x≤3*t)
    (hc : a (4*(q*x))*a x≤d*(a (2*x)*a (q*x))) :
    a (q*x)*a x≤d*(a (2*x)*a t) := by
  have hh := h.product (by decide : 0<3) (by decide : 0<3) (by omega : 1<t)
    (.inl (by decide)) (by omega)
  have hi := Nat.le_trans (Nat.mul_le_mul (term_mono ht') (term_mono ht'))
    (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(3*t)≤4*(q*x)))))
  have he := Nat.mul_le_mul_right (a x) hi
  rw [Nat.mul_right_comm (a (4*(q*x))) (a t)] at he
  have hu := Nat.le_trans he (Nat.mul_le_mul_right (a t) hc)
  rw [Nat.mul_assoc (a (q*x)),Nat.mul_assoc d,Nat.mul_assoc (a (2*x)),
    Nat.mul_left_comm (a (2*x)) (a (q*x)),Nat.mul_left_comm d (a (q*x))] at hu
  exact Nat.le_of_mul_le_mul_left hu (positive (by omega))

theorem Prior.to_twice (h : Prior n) (hx : 1<x) (hy : 4*(q*x)<n)
    (hq : 2≤q) (hc : a (4*(q*x))*a x≤d*(a (2*x)*a (q*x))) :
    a ((2*q-1)*x)≤d*a (q*x) := by
  have hh := Nat.mul_le_mul_right x (by omega : 2*q-1≤2*q)
  rw [Nat.mul_assoc 2 q] at hh
  have hi := h.product (by decide : 0<2) (by omega : 0<2*q-1)
    hx (.inr (by omega)) (by omega)
  have hu := Nat.le_trans hi (Nat.le_trans (Nat.mul_le_mul_right (a x)
    (term_mono (by omega : 2*((2*q-1)*x)≤4*(q*x)))) hc)
  rw [Nat.mul_left_comm d] at hu
  exact Nat.le_of_mul_le_mul_left hu (positive (by omega))

theorem Prior.from_third (h : Prior n) (hx : 1<x) (hy : 4*(q*x)<n)
    (hq : 2≤q) (hl : 9≤q*x) (ht : 3*t≤q*x+2) (ht' : q*x≤3*t)
    (hc : a (4*(q*x))*a x≤d*(a (2*x)*a (q*x)))
    (ho : ¬2∣r) (hr : 0<r) (hr' : 2*r≤2*q-1) :
    a (r*x)≤d*d*a t := by
  have hh := Nat.mul_le_mul_right x hr'
  rw [Nat.mul_assoc 2 r] at hh
  have hs := Nat.mul_le_mul_right x (by omega : 2*q-1≤2*q)
  rw [Nat.mul_assoc 2 q] at hs
  have hi := h.product (by decide : 0<2) hr hx (.inr ho) (by omega)
  have ht₁ := h.third_cost hy hl ht ht' hc
  have hu := Nat.le_trans hi (Nat.mul_le_mul_right (a x)
    (Nat.le_trans (term_mono hh) (h.to_twice hx hy hq hc)))
  rw [Nat.mul_assoc d] at hu
  have hv := Nat.le_trans hu (Nat.mul_le_mul_left d ht₁)
  rw [←Nat.mul_assoc d d,Nat.mul_left_comm (d*d)] at hv
  exact Nat.le_of_mul_le_mul_left hv (positive (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.third_cost
#print axioms A211384Rounding.Prior.to_twice
#print axioms A211384Rounding.Prior.from_third
