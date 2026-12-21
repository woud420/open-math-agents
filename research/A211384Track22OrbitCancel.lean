import A211384Track22CofaceException

/-!
# Accounting for all cancellation in a binary deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_cancel (_hr : 0<r) (hx : 0<x) :
    cofaceFree 2 (r*x) x * G 2 r x = Q 2 x := by
  rw [coface_free_eq (by decide) hx,G,residual_mul]

theorem orbit_cancel_charge (hr : 2<r) (hx : 0<x) :
    cofaceFree 2 (r*x) x * G 2 r x * a x ≤ a (r*x-1) := by
  rw [orbit_cancel (by omega : 0<r) hx,quot]
  exact term_mono (by have := Nat.mul_lt_mul_of_pos_right hr hx;omega)

end A211384Rounding
#print axioms A211384Rounding.orbit_cancel
#print axioms A211384Rounding.orbit_cancel_charge
