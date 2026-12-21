import A211384Track22FiniteOrbitStrideWidth
import A211384Track22OrbitCenter
import A211384Track22JointManyLong
import A211384Track22FiniteRungStretch

/-!
# A prime deletion quotient raised to every power fitting the other side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_center_power (h : Peak p q (r*x)) (hr : IsPrime r)
    (ho : q≠2 ∨ ¬2∣r) (hx : 0<x) (hk : rungStretch r k≤q) :
    Q r (p*x)^k≤Q q (r*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := Nat.mul_pos (by omega : 0<p) hx
  have hn : q*(p*x)<p*q*(r*x) := by
    rw [Nat.mul_left_comm q p,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (lt_index hr.large hx) (Nat.mul_pos (by omega) (by omega))
  have hv' := lt_index hp hx
  have hh := h.before.rung_stretch_cost hr (by omega : 1<p*x)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hn)
  exact le_trans hh (le_trans (many_q_mono hv hk) (h.symm.joint_project hr.large ho hx))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_power
