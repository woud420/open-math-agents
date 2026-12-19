import A211384Track22GridCost
import A211384Track22FiniteHalving

/-!
# A pointwise bound for three distinct primes with arbitrary exponents
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem grid_three_dvd (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hc : ThreePrimesOnly r s t x)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x))))) :
    a (2*(r*(s*(t*x))))*a (s*(2*x))*a (t*(2*x)) ∣
      a (r*(s*(2*x)))*a (r*(t*(2*x)))*a (s*(t*(2*x))) := by
  have hd := end_shifted_gcd twoPrime hr hs ht hx hc hz hm
  unfold upperTriple lowerTriple at hd
  have hh : tripleGcd r s t (2*x)*a (2*x)∣a (r*(2*x)) := by
    rw [←quot r (2*x)]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _
  rw [show r*(s*(t*(2*x)))=2*(r*(s*(t*x))) by ac_rfl,
    ←Nat.mul_assoc (tripleGcd ..),←Nat.mul_assoc (tripleGcd ..),
    ←Nat.mul_assoc (tripleGcd ..)] at hd
  apply Nat.dvd_of_mul_dvd_mul_left
    (positive (Nat.mul_pos (by have := hr.large;omega : 0<r) (by omega : 0<2*x)))
  rw [show a (r*(2*x))*(a (2*(r*(s*(t*x))))*a (s*(2*x))*a (t*(2*x))) =
    a (2*(r*(s*(t*x))))*a (r*(2*x))*a (s*(2*x))*a (t*(2*x)) by ac_rfl,
    ←Nat.mul_assoc (a (r*(2*x))),←Nat.mul_assoc (a (r*(2*x)))]
  exact Nat.dvd_trans hd (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right
    (Nat.mul_dvd_mul_right hh _) _) _)

theorem Prior.grid_three_bound (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x) (hc : ThreePrimesOnly r s t x)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (hn : r*(s*(t*x))<n) (hg : GridThree r s t) :
    Q 2 (r*(s*(t*x)))*a (s*(2*x)) ≤ a (r*(s*(t*x))-1) := by
  have h₁ := hr.large
  have h₂ := hs.large
  have h₃ := ht.large
  have hu := Nat.mul_pos (by omega : 0<t) (by omega : 0<2*x)
  have hv := Nat.mul_pos (by omega : 0<s) (by omega : 0<2*x)
  have hp := Nat.mul_pos (positive (Nat.mul_pos (by omega : 0<r) hv))
    (positive (Nat.mul_pos (by omega : 0<r) hu))
  have hh := Nat.le_trans (Nat.le_of_dvd
    (Nat.mul_pos hp (positive (Nat.mul_pos (by omega : 0<s) hu)))
    (grid_three_dvd hr hs ht hx hc hz hm)) (h.grid_three_cost h₁ hx hg hn)
  rw [←quot 2 (r*(s*(t*x))),Nat.mul_right_comm (Q ..)] at hh
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hh (positive hu))
    (positive (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hx))))

end A211384Rounding
#print axioms A211384Rounding.grid_three_dvd
#print axioms A211384Rounding.Prior.grid_three_bound
