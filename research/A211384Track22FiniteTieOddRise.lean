import A211384Track22FiniteTieChainResult
import A211384Track22FiniteFiveMin

/-!
# A second large increase for the odd triple support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_odd_double (hx : 0<x)
    (hc : ThreePrimesOnly 3 5 7 x) (hm : a (2*(105*x))=modulus (2*(105*x)))
    (hu : a (105*x-1)<2*Q 2 (105*x)) :
    a (21*x)*a (15*x)<2*a (42*x) := by
  have hs : OddSupport 3 5 7 x := fun p hp _ he=> hc p hp he
  rw [show 105*x=3*(5*(7*x)) by omega] at hm
  have hd := lane_fee (by decide : 1<3) (by decide : 1<5) (by decide : 1<7) hx hs hm
  rw [show 3*(5*(7*x))=105*x by omega, show 5*(7*x)=35*x by omega,
    show 3*(7*x)=21*x by omega, show 3*(5*x)=15*x by omega] at hd
  have hf := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (q_pos (by decide) (by omega))
    (q_pos (by decide) (by omega))) (q_pos (by decide) (by omega))) hd
  have hh := Nat.lt_of_le_of_lt (term_mono (by omega : 2*(35*x)≤105*x-1))
    (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ hf))
  rw [←quot 2 (35*x),Nat.mul_assoc (Q 2 (35*x)),Nat.mul_left_comm] at hh
  have hw := Nat.lt_of_mul_lt_mul_left hh
  have hv := Nat.lt_of_le_of_lt (term_mono (by omega : 2*(15*x)≤35*x)) hw
  rw [←quot 2 (15*x),←Nat.mul_assoc 2, Nat.mul_comm _ (Q 2 (15*x))] at hv
  have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hv)
    (positive (by omega : 0<21*x))
  rw [Nat.mul_comm (a (15*x)),Nat.mul_assoc,quot] at ht
  rwa [show 42*x=2*(21*x) by omega]

theorem Prior.tie_odd_rise (h : Prior n) (hx : 0<x) (hn : 105*x<n)
    (hc : ThreePrimesOnly 3 5 7 x) (ha : 2*a (105*x-1)<a (105*x))
    (hm : a (2*(105*x))=modulus (2*(105*x)))
    (hu : a (105*x-1)<2*Q 2 (105*x)) :
    a (21*x)*a (14*x)*a (10*x)<2*a (42*x) := by
  rw [Nat.mul_assoc,Nat.mul_comm (a (14*x))]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt
    (h.small_105_rise hx hn hc ha hm hu))) (tie_odd_double hx hc hm hu)

end A211384Rounding
#print axioms A211384Rounding.tie_odd_double
#print axioms A211384Rounding.Prior.tie_odd_rise
