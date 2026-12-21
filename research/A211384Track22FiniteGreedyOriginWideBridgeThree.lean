import A211384Track22FiniteGreedyOriginWideBridgeSlot

/-!
# An exact three-way inequality retaining both upper cofactor gains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_bridge_three (h : Peak p p (r*s*x))
    (hr : 1<r) (hs : 1<s) (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1)) :
    a (r*s*x-1)*a (r*s*x)*(a (p*p*(s*x))*a (p*p*(r*x)))<
      4*a (p*(r*s*x))*(originTriangle p r s x*(a (p*(s*x))*a (p*(r*x))*a (p*p*x))) := by
  have hi : p*p*(s*x)∣p*p*(r*s*x) := by
    rw [Nat.mul_assoc r]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  have hj : p*p*(r*x)∣p*p*(r*s*x) := by
    rw [Nat.mul_comm r s,Nat.mul_assoc s]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  have hp := h.pair.left.large
  have hx := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h.base)
  have hl : p*p*(s*x)<p*p*(r*s*x) := by
    rw [Nat.mul_assoc r]
    exact Nat.mul_lt_mul_of_pos_left (lt_index hr (by positivity)) (by positivity)
  have hm : p*p*(r*x)<p*p*(r*s*x) := by
    rw [Nat.mul_comm r s,Nat.mul_assoc s]
    exact Nat.mul_lt_mul_of_pos_left (lt_index hs (by positivity)) (by positivity)
  have ht := h.origin_bridge_gcd hh hi hj hl hm (by positivity) (by positivity)
  have h₁ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(s*x)))=G r p (p*(s*x))*a (p*(s*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₂ : Nat.gcd (a (p*(r*s*x))) (a (p*p*(r*x)))=G s p (p*(r*x))*a (p*(r*x)) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  have h₃ : Nat.gcd (a (p*p*(s*x))) (a (p*p*(r*x)))=G s r (p*p*x)*a (p*p*x) :=
    by rw [←origin_triangle_gcd];congr 2 <;> ac_rfl
  rw [h₁,h₂,h₃] at ht
  exact lt_of_lt_of_eq ht (by unfold originTriangle;ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_bridge_three
