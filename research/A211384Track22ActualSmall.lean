import A211384Track22ActualDisplace

/-!
# The possible prime scales of the first failure
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.swap (h : FirstTilt n z x y) (hx : 3*z ≤ x) :
    FirstTilt n z y x := by
  have hr := h.right
  exact ⟨⟨h.base,by omega,hx,by rw [Nat.mul_comm]; exact h.fit,
    by rw [Nat.mul_comm (a y)]; exact h.loss⟩,h.before,h.last⟩

theorem FirstTilt.scales (h : FirstTilt n z (p*z) (q*z))
    (hp : p.Prime) (hq : q.Prime) (hl : p ≤ q) :
    (p=2 ∧ (q=3 ∨ q=5 ∨ q=7)) ∨ p=3 ∧ q=3 := by
  have hz := h.base
  have ha := hp.two_le
  have hb := Nat.le_of_mul_le_mul_right h.right (by omega)
  have hv := Nat.lt_of_mul_lt_mul_right h.small.2
  by_cases he : p=2
  · refine .inl ⟨he,?_⟩
    interval_cases q <;> first | omega | revert hq; decide
  have hh := h.swap (Nat.mul_le_mul_right _ (by omega))
  have := Nat.lt_of_mul_lt_mul_right hh.small.1
  omega

theorem FirstTilt.square_three (h : FirstTilt n z (3*z) (3*z)) :
    n = 9*z ∧ Q 3 (3*z) < Q 3 z ∧ Q 3 z ≤ Q 3 (3*z-1) ∧
      (Q 3 z - Q 3 (3*z)) * a z < a (3*z)-a (3*z-1) ∧
      (Q 3 z - Q 3 (3*z)) * a z < modulus (3*z) := by
  have hz := h.base
  have ht := h.tight
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at ht
  have := Nat.le_of_mul_le_mul_right ht (by omega)
  have hn := h.floor
  have he : n=9*z := by omega
  have hl := h.loss
  rw [show n=3*(3*z) by omega,←quot 3 (3*z),Nat.mul_right_comm,
    show a (3*z)*a (3*z) = (Q 3 z * a z)*a (3*z) by rw [quot]] at hl
  have hd := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hl)
  have hv := h.ternary_pre hz (by omega : 2*z ≤ 3*z-1) (by omega)
  have hg := cost (by decide : 0 < 3) (by omega : 3 ≤ 3*z) hv (Nat.le_refl _)
  have hs : (Q 3 z-Q 3 (3*z)) * a (3*z) < Q 3 z*(a (3*z)-a (3*z-1)) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_right (a (3*z)) hd.le
    have := positive (by decide : 0 < 3)
    omega
  rw [←quot 3 z, Nat.mul_left_comm] at hs
  have := Nat.lt_of_mul_lt_mul_left hs
  rw [quot] at this
  have := step_le (by omega : 3 ≤ 3*z)
  exact ⟨he,hd,hv,by omega,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.swap
#print axioms A211384Rounding.LastFall.FirstTilt.scales
#print axioms A211384Rounding.LastFall.FirstTilt.square_three
