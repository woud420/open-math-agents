import A211384Track22FiniteGreedyOriginRawBound

/-!
# A uniform multiplicative allowance for all rows and for the reset quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRawFee (p z b : Nat) := originRawBill (p*p*z) b*originQuadD b (p*p*z)
def originRawTax (p z b : Nat) := originRawFee p z b ^ 2

theorem origin_raw_fee_pos (p z b : Nat) : 0<originRawFee p z b :=
  Nat.mul_pos (origin_raw_bill_pos ..) (origin_quad_positive ..)

theorem origin_raw_fee (hz : 0<p*p*z) (hd : i∣p*p*z) (b : Nat) :
    originRawBill (p*p*z) b*originQuadD b i≤originRawFee p z b :=
  Nat.mul_le_mul_left _ (origin_level_mono (Nat.lcmUpto_pos b) (Nat.le_of_dvd hz hd))

theorem Peak.origin_raw_cell (h : Peak p p z) (hi : CornerIndex z i) (hl : 1< i) (b : Nat) :
    OriginRatio (originRawLow b p) (originRawHigh b p) (originRows p i) (originRawTax p z b) := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.mul_pos (Nat.mul_pos hp' hp') (Nat.zero_lt_of_lt h.base)
  have ht := Nat.mul_pos hp' hi.1
  have he := Nat.mul_lt_mul_of_pos_left hi.2.1 (Nat.mul_pos hp' hp')
  have hd := Nat.mul_dvd_mul_left (p*p) hi.2.2
  rw [Nat.mul_assoc] at hd
  have hv := (origin_raw_lower hz hp hi.1 (Nat.dvd_trans (Nat.dvd_mul_left ..) hd) b).1
  have hu := (origin_raw_upper hz hp ht hd b).1
  have hx := h.before p p i h.pair hl he
  have h₁ := origin_raw_fee hz (Nat.dvd_trans hi.2.2 (Nat.dvd_mul_left ..)) b
  have h₂ := origin_raw_fee hz hd b
  have h₃ := le_trans hu (Nat.mul_le_mul_left _ h₂)
  apply le_trans hv
  apply le_trans (Nat.mul_le_mul (le_trans hx h₃) h₁)
  rw [originRawTax,pow_two,origin_raw_parallel_product hp hi.1]
  exact le_of_eq (by ac_rfl)

theorem Peak.origin_raw_total (h : Peak p p z) (he : a (p*z)=modulus (p*z)) (b : Nat) :
    slots p p z * (∏ j∈originBoard p (originCaps p z),originRawHigh b p j) <
      originRawTax p z b * (∏ j∈originBoard p (originCaps p z),originRawLow b p j) := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.zero_lt_of_lt h.base
  have ht := Nat.mul_pos hp' hz
  have hu := Nat.mul_pos (Nat.mul_pos hp' hp') hz
  have hd : p*z∣p*p*z := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have h₁ := (origin_raw_upper hu hp hz hd b).2
  have h₂ := (origin_raw_lower hu hp ht (dvd_of_eq (Nat.mul_assoc p p z).symm) b).2
  have hv := origin_raw_fee hu hd b
  have h₃ := le_trans h₁ (Nat.mul_le_mul_left _ hv)
  have h₄ := le_trans h₂ (Nat.mul_le_mul_left _ hv)
  have hk := (coface_price hp.large hp.large hz).1
  rw [show Q p z=K p z by rw [Q,K,he]] at hk
  rw [origin_board_all hp hz,←origin_raw_parallel_stem hp hz,originRawTax,Nat.pow_two]
  change slots p p z * originRawStem b p (p*z)<_ * originRawStem b p z
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h₄)
  rw [←Nat.mul_assoc]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hk h₃) (origin_raw_fee_pos p z b))
  exact le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_raw_total
#print axioms A211384Rounding.Peak.origin_raw_cell
