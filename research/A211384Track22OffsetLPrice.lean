import A211384Track22OffsetLLift

/-!
# Controlling the semiprime jump by a tripling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem offset_q40 : 39≤Q 3 24 := by decide

theorem Prior.offset_thirteen (h : Prior n) (hz : 24≤z) (hn : 13*z<n) :
    Q 3 z*39 ≤ Q 13 z := by
  have hh := h.tri_move (by decide : 0<3) (by decide) (by decide : 1<24)
    (by omega : 0<3*z) (by omega : 3*(3*z+24)≤13*z) hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.mul_right_comm _ 39,quot,quot,Nat.mul_comm (a _)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ offset_q40) hh

theorem Prior.offset_lift_price (h : Prior n) (hz : 24≤z)
    (hr : IsPrime r) (hs : IsPrime t) (hx : 2000*z≤r) (hy : 2000*z≤t)
    (hn : r*t<n) : Q 3 z * modulus (r*t) ≤ a (r*t-1) := by
  obtain ⟨x,hx',hh,hc⟩ := h.offset_lift_pair hr hs (by omega) (by omega) hx hn
  have hv := h.tri_move (by decide : 0<13) (by decide) (by omega : 1<z)
    hx' (by omega : 13*(x+z)≤r*t-1) (by omega)
  have hu := h.offset_thirteen hz (by omega)
  have hi := Nat.mul_le_mul_left (Q 3 z) hc
  rw [←Nat.mul_assoc] at hi
  exact Nat.le_trans hi (Nat.le_trans (Nat.mul_le_mul_right _ hu) hv)

end A211384Rounding
#print axioms A211384Rounding.offset_q40
#print axioms A211384Rounding.Prior.offset_thirteen
#print axioms A211384Rounding.Prior.offset_lift_price
