import A211384Track22RecoverFront

/-!
# The two decreases and the intervening recoveries
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.binary_span (h : FirstTilt n z (2*z) y)
    (hy : 3*(z+1) ≤ y) :
    Q 2 (z+1) ≤ Q 2 y ∧ Q 2 y < Q 2 z ∧ Q 2 z ≤ Q 2 (y-1) ∧
    (∀ b, z < b → 3*b ≤ y → Q 2 b ≤ Q 2 y) ∧
    (∀ t, 3*z ≤ t → t < y → Q 2 z ≤ Q 2 t) := by
  have hn := (h.binary (by omega)).1
  obtain ⟨hu,hd⟩ := h.binary_after (Nat.lt_succ_self z) hy
  exact ⟨hu,hd,h.binary_pre h.base (by omega) (by omega),
    fun _ hb hl => (h.binary_after hb hl).1,fun _ ht hl => h.binary_pre h.base ht (by omega)⟩

theorem FirstTilt.ternary_span (h : FirstTilt n z x (3*z))
    (hx : 2*(z+1) ≤ x) :
    Q 3 (z+1) ≤ Q 3 x ∧ Q 3 x < Q 3 z ∧ Q 3 z ≤ Q 3 (x-1) ∧
    (∀ b, z < b → 2*b ≤ x → Q 3 b ≤ Q 3 x) ∧
    (∀ t, 2*z ≤ t → t < x → Q 3 z ≤ Q 3 t) := by
  have hn := h.floor
  obtain ⟨hu,hd⟩ := h.ternary_after (Nat.lt_succ_self z) hx
  exact ⟨hu,hd,h.ternary_pre h.base (by omega) (by omega),
    fun _ hb hl => (h.ternary_after hb hl).1,fun _ ht hl => h.ternary_pre h.base ht (by omega)⟩

theorem move_cost (hp : 0 < p) (hz : 1 < z) (hu : Q p (z+1) ≤ b) (hd : b < Q p z) :
    (Q p z-b)*a z+a p ≤ b*(a (z+1)-a z) ∧ a z < b*modulus (z+1) := by
  have hg := cost hp (by omega : 3 ≤ z+1) (by rw [Nat.add_sub_cancel] : Q p z ≤ Q p (z+1-1)) hu
  rw [Nat.add_sub_cancel] at hg
  have he := Nat.mul_le_mul_right (a z) (show b+1 ≤ Q p z by omega)
  have ht := Nat.mul_le_mul_left b (step_le (by omega : 3 ≤ z+1))
  rw [Nat.add_mul,Nat.one_mul] at he
  rw [Nat.add_sub_cancel,Nat.mul_add] at ht
  rw [Nat.sub_mul,Nat.mul_sub]
  have := positive hp
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.binary_span
#print axioms A211384Rounding.LastFall.FirstTilt.ternary_span
#print axioms A211384Rounding.LastFall.move_cost
