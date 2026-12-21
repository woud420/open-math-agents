import A211384Track22OrbitCenterStep

/-!
# Repeating the comparison for a whole odd product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_center_stack (h : Prior n) (hr : ¬2∣r) (hx : 1<x)
    (hn : r^k*x<n) : Q r x^k≤Q (r^k) x := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero]
    exact q_pos (by decide) (by omega)
  | succ k ih =>
    have hr' : 0<r := by omega
    rw [Nat.pow_succ',Nat.mul_assoc] at hn
    rw [Nat.pow_succ',Nat.pow_succ']
    refine Nat.le_trans (Nat.mul_le_mul_left _ (ih (Nat.lt_of_le_of_lt
      (Nat.le_mul_of_pos_left _ hr') hn))) ?_
    exact h.orbit_center_extend hr hx (Nat.pow_pos hr') hn

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_center_stack
