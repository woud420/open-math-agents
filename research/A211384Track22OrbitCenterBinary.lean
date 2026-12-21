import A211384Track22OrbitCenterStack

/-!
# Appending the binary quotient at the cost of one extra unit before doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_center_binary (h : Prior n) (hx : 1<x) (hu : 0<u)
    (he : 2^k*(u+1)≤v) (hn : v*(2*x)<n) :
    Q 2 x^k*Q u (2*x)≤Q v (2*x) := by
  have hi : ¬2∣(2*u+1) := by omega
  have hj : 2^k*((2*u+1+1)*x)≤v*(2*x)+x := by
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    rw [show 2*u+1+1=(u+1)*2 by omega,Nat.mul_assoc (u+1),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ he
  have hh := h.repeat_odd hx (by omega : 0<2*u+1) hi hj hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<2*x))
  rw [Nat.mul_assoc,quot,quot,Nat.mul_left_comm u 2,←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _
    (term_mono (Nat.mul_le_mul_right x (by omega : 2*u≤2*u+1)))) hh

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_center_binary
