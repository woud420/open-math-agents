import A211384Track22OrbitInsetAbsorb

/-!
# Transfer to an odd multiple of either factor at an arbitrary product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_change (h : Prior n) (hx : 1 < x) (hw : 0 < w)
    (ho : ¬2 ∣ w) (hy : 0 < y) (hn : (w*x)*y < n)
    (hb : b*(a x*a y) < c*a (x*y)) :
    b*(a (w*x)*a y) < c*a ((w*x)*y) := by
  have hh := h.row hw hy hx (.inl ho) (by rw [Nat.mul_comm y x,← Nat.mul_assoc];exact hn)
  rw [Nat.mul_comm y x] at hh
  have hg := Nat.mul_lt_mul_of_pos_left hb (q_pos hw (by omega : 0 < x))
  rw [Nat.mul_left_comm (Q w x) b, ← Nat.mul_assoc (Q w x),quot,
    Nat.mul_left_comm (Q w x) c] at hg
  have hd := Nat.mul_le_mul_right (a (x*y)) hh
  rw [quot,← Nat.mul_assoc] at hd
  exact Nat.lt_of_lt_of_le hg (Nat.mul_le_mul_left _ hd)

theorem Prior.orbit_inset_even (h : Prior n) (hx : 1 < x) (ho : ¬2 ∣ x)
    (hy : 0 < y) (he : 2 ∣ y) (hn : x*y < n) (hb : 3*b < Q 2 x) :
    b*(a x*a y) < a (x*y) := by
  obtain ⟨u,hu⟩ := he
  have ht := h.orbit_mesh_even (by omega : 0 < u) hx ho
    (by rw [← Nat.mul_assoc, ← hu, Nat.mul_comm];exact hn) (Nat.le_refl _)
  rw [← Nat.mul_assoc 2 u,← hu,Nat.mul_comm (a y),Nat.mul_comm y x] at ht
  have ha := Nat.mul_lt_mul_of_pos_right hb (Nat.mul_pos (positive (by omega)) (positive hy) :
    0 < a x*a y)
  rw [Nat.mul_assoc 3 b] at ha
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_change
#print axioms A211384Rounding.Prior.orbit_inset_even
