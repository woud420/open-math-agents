import A211384Track22OrbitInsetBox

/-!
# A doubled intermediate product is enough for any two large indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_product (h : Prior n) (hk : 0 < k) (hx : 16*k ≤ x)
    (hy : 16*k ≤ y) (hn : x*y ≤ k*n) :
    ∃ t, x ≤ t ∧ y ≤ t ∧ x*y ≤ 4*k*t ∧ k*(2*t) < x*y ∧
      Q 2 t * (a x*a y) ≤ a (2*t)*a (4*k) := by
  have ht := Nat.mul_le_mul_left 2 hn
  rw [← Nat.mul_assoc 2 k] at ht
  have hu := Nat.mul_le_mul_right n (show 2*k ≤ 4*k by omega)
  obtain ⟨t,ha,hb,hc,hd,he⟩ := h.orbit_inset_box (x:=x) (y:=y) (by omega : 1 < 4*k)
    (by omega) (by omega) (by omega)
  rw [show 4*k*t=2*(k*(2*t)) by
    rw [Nat.mul_left_comm k 2,← Nat.mul_assoc 2 2,← Nat.mul_assoc 4 k]] at hd
  have hv := Nat.mul_le_mul_left (Q 2 t) he
  rw [← Nat.mul_assoc (Q 2 t) (a t),quot] at hv
  exact ⟨t,ha,hb,hc,by omega,hv⟩

theorem Prior.orbit_inset_threshold (h : Prior n) (hk : 0 < k) (hx : 16*k ≤ x)
    (hy : 16*k ≤ y) (hn : x*y ≤ k*n)
    (hb : ∀ t, x ≤ t → 2*t < n → b*a (4*k) < Q 2 t) :
    b*(a x*a y) < a (x*y/k) := by
  obtain ⟨t,ha,_,_,hd,he⟩ := h.orbit_inset_product hk hx hy hn
  have ht := hb t ha (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hd hn))
  have hs := Nat.mul_lt_mul_of_pos_right ht (Nat.mul_pos (positive (by omega)) (positive (by omega)) :
    0 < a x*a y)
  rw [Nat.mul_right_comm] at hs
  apply Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hs he))
  apply term_mono
  rw [Nat.le_div_iff_mul_le hk,Nat.mul_comm]
  exact Nat.le_of_lt hd

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_product
#print axioms A211384Rounding.Prior.orbit_inset_threshold
