import A211384Track22RecoverFrontEight

/-!
# Charging the full quotient drop to a single prime modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.third_bill (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hy : z < q) :
    Q 2 q ≤ Q 2 (3*q) ∧ Q 2 (3*q) < Q 2 z ∧
    Q 3 q ≤ Q 3 (2*q) ∧ dropAt z (3*q)*Q 3 q < 4*Q 2 z := by
  have hz := h.base
  obtain ⟨h₁,h₂⟩ := h.binary_after hy le_rfl
  refine ⟨h₁,h₂,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (q_pos (by decide : 0 < 2) hp.pos)
    rw [← switch_products 2 3 q hp.pos,Nat.mul_comm (Q 3 q)]
    exact Nat.mul_le_mul_right _ h₁
  have h₃ := (h.binary (by omega)).2.2.1
  have hx := immediate_cost (by decide : 0 < 2) (by omega : 3 ≤ 3*q) h₃ h₂
  have hm : modulus (3*q) ≤ 4*a q := semi_mod threePrime (prime_iff.mpr hp)
  have hv := ((Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le hx).trans_le
    (Nat.mul_le_mul_left _ hm)
  rw [←quot 3 q,←Nat.mul_assoc,←Nat.mul_assoc (Q 2 z),Nat.mul_comm (Q 2 z)] at hv
  exact Nat.lt_of_mul_lt_mul_right hv

theorem FirstTilt.third_drop (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q) :
    1 ≤ dropAt z (3*q) ∧ dropAt z (3*q) ≤ 3 ∧ Q 2 (3*q)+1 ≤ Q 2 z ∧
      Q 2 z ≤ Q 2 (3*q)+3 := by
  have hy : z < q := by omega
  have hh := h.third_slow hp (by omega : 1 < (2*z+2)/3) hu (by omega) hy
  have hv := (h.third_bill hp hy).2.1
  have he := hh.trans_le (Nat.mul_le_mul_left _ (term_mono (by omega : (2*z+2)/3 ≤ z)))
  have hk := Nat.lt_of_mul_lt_mul_right he
  unfold dropAt at *
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.third_bill
#print axioms A211384Rounding.LastFall.FirstTilt.third_drop
