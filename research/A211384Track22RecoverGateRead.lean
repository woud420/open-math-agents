import A211384Track22RecoverGatePowers

/-!
# Reading an earlier term from a later quotient and its predecessor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem multi_quot (hp : 1 < p) (hi : 0 < i) : multiplier (p*i)*K p i = Q p i := by
  apply Nat.eq_of_mul_eq_mul_right (positive hi)
  rw [Nat.mul_assoc,pitch hp hi,quot,multiplier_eq (Nat.mul_pos (by omega) hi)]

theorem late_band (hp : 1 < p) (hi : 3 ≤ i) (hm : a i < multiplier (p*i)) :
    Q p i*(a i-1) < a (p*i-1) ∧ a (p*i-1) < Q p i*a i := by
  have ht := lt_index hp (by omega : 0 < i)
  have hk := pitch_pos hp (by omega : 0 < i)
  have hh := Nat.mul_lt_mul_of_pos_right hm hk
  rw [multi_quot hp (by omega),Nat.mul_comm (a i),pitch hp (by omega)] at hh
  have hx := step_le (by omega : 3 ≤ p*i)
  have hv := positive (by omega : 0 < i)
  have he := gap (Nat.sub_le (p*i) 1)
  have hb := positive (by omega : 0 < p*i-1)
  rw [Nat.mul_sub,Nat.mul_one,quot]
  omega

theorem late_read (hp : 1 < p) (hi : 3 ≤ i) (hm : a i < multiplier (p*i)) :
    a (p*i-1)/Q p i = a i-1 := by
  obtain ⟨hl,hu⟩ := late_band hp hi hm
  have hh := q_pos (by omega : 0 < p) (by omega : 0 < i)
  rw [Nat.mul_comm (Q p i)] at hl hu
  have := (Nat.le_div_iff_mul_le hh).mpr hl.le
  have := (Nat.div_lt_iff_lt_mul hh).mpr hu
  omega

theorem late_unit (hp : 1 < p) (hi : 3 ≤ i) (hm : a i < multiplier (p*i)) :
    a i = a (i-1)+1 ↔ a (p*i-1)/Q p i = a (i-1) := by
  rw [late_read hp hi hm]
  have := increases (i-1)
  rw [Nat.sub_add_cancel (by omega)] at this
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.multi_quot
#print axioms A211384Rounding.LastFall.late_band
#print axioms A211384Rounding.LastFall.late_read
#print axioms A211384Rounding.LastFall.late_unit
