import A211384Track22OrbitCenter

/-!
# Transporting each missing quotient through an arbitrary positive multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_center_step (h : Prior n) (hr : ¬2∣r) (hx : 1<x)
    (hc : 0<c) (hn : r*(c*(r*x))<n) : Q r x*Q c (r*x)≤Q (r*c) (r*x) := by
  have hr' : 0<r := by omega
  have ht := h.row hr' (Nat.mul_pos hc hr') hx (.inl hr)
    (by rw [Nat.mul_assoc c];exact hn)
  rw [Nat.mul_assoc c] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hr' (by omega : 0<x)))
  rw [Nat.mul_assoc,quot,quot,Nat.mul_assoc r c]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.le_of_eq (quot ..))

theorem Prior.orbit_center_extend (h : Prior n) (hr : ¬2∣r) (hx : 1<x)
    (hc : 0<c) (hn : r*(c*x)<n) :
    Q r x*Q c x≤Q (r*c) x := by
  have ht := h.row (by omega : 0<r) hc hx (.inl hr) hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.mul_assoc,quot,quot,Nat.mul_assoc r c]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.le_of_eq (quot ..))

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_center_step
#print axioms A211384Rounding.Prior.orbit_center_extend
