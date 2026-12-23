import A211384Track22RecoverRimLast

/-!
# An upper bound on each of the two greedy multipliers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem quotient_mult (hp : 1 < p) (hz : 3 ≤ z) :
    Q p z = multiplier (p*z)*K p z := by
  apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < z))
  rw [quot,Nat.mul_assoc,pitch hp (by omega),multiplier_eq (by
    have := lt_index hp (by omega : 0 < z);omega)]

theorem mult_bill (hp : 1 < p) (hz : 3 ≤ z)
    (he : Q p z*(a z-a (z-1)) ≤ a (p*z)-a (p*z-1)+d) :
    multiplier (p*z)*(a z-a (z-1)) * K p z ≤ a z*K p z + d := by
  have hg := step_le (by have := lt_index hp (by omega : 0 < z);omega : 3 ≤ p*z)
  rw [quotient_mult hp hz,Nat.mul_right_comm] at he
  rw [Nat.mul_comm (a z),pitch hp (by omega)]
  omega

theorem FirstTilt.close_mult (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (hz : 6 ≤ z) :
    multiplier (2*z)*(a z-a (z-1)) ≤ a z ∧
    multiplier (3*z)*(a z-a (z-1)-1) < a z := by
  obtain ⟨h₁,h₂⟩ := h.close_costs hc hz
  have hs := mult_bill (d:=0) (by decide : 1 < 2) (by omega : 3 ≤ z) h₁
  have ht := mult_bill (by decide : 1 < 3) (by omega : 3 ≤ z) h₂
  have hv := (h.close_digit hc).1
  have hh := (Nat.le_mul_of_pos_left _ (q_pos (by decide : 0 < 2) (by omega : 0 < z))).trans_lt hv
  rw [quotient_mult (by decide) (by omega)] at hh
  refine ⟨Nat.le_of_mul_le_mul_right hs (pitch_pos (by decide) (by omega)),?_⟩
  have ha := positive (by omega : 0 < z)
  have hb := pitch_pos (by decide : 1 < 3) (by omega : 0 < z)
  have := Nat.mul_pos ha hb
  apply Nat.lt_of_mul_lt_mul_right (a:=K 3 z)
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.quotient_mult
#print axioms A211384Rounding.LastFall.mult_bill
#print axioms A211384Rounding.LastFall.FirstTilt.close_mult
