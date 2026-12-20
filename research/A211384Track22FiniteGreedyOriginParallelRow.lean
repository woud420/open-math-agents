import A211384Track22FiniteGreedyOriginParallel

/-!
# The normalized ratio at every retained prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_parallel_row (h : Peak p p z) (hm : OriginLaminar (p*p*z) b)
    (hb : 0<b) (hi : CornerIndex z i) (hl : 1< i) :
    OriginRatio (originLow b p) (originHigh b p) (originRows p i) (originToll p z b) := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.mul_pos (Nat.mul_pos hp' hp') (Nat.zero_lt_of_lt h.base)
  have ht := Nat.mul_pos hp' hi.1
  have he := Nat.mul_lt_mul_of_pos_left hi.2.1 (Nat.mul_pos hp' hp')
  have hd := Nat.mul_dvd_mul_left (p*p) hi.2.2
  rw [Nat.mul_assoc] at hd
  have hv := (hm.column hb hp hi.1 (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)).1
  have hu := (hm.column hb hp ht hd).2
  have hx := h.before p p i h.pair hl he
  have h₁ := origin_level_mono hb (Nat.le_of_dvd hz (Nat.dvd_trans hi.2.2 (Nat.dvd_mul_left ..)))
  have h₂ := origin_level_mono hb (Nat.le_of_dvd hz hd)
  have h₃ : 0<originColumn b p (p*i) :=
    Finset.prod_pos fun _ hj=>origin_pure_pos (Nat.mul_pos hp' (origin_rows_pos hj)) _
  have h₄ := le_trans (Nat.le_of_dvd (Nat.mul_pos h₃ (Nat.pow_pos hb)) hu)
    (Nat.mul_le_mul_left _ h₂)
  apply le_trans (Nat.le_of_dvd (Nat.mul_pos (q_pos hp' hi.1) (Nat.pow_pos hb)) hv)
  apply le_trans (Nat.mul_le_mul (le_trans hx h₄) h₁)
  rw [originToll,pow_two,origin_parallel_product hp hi.1]
  exact le_of_eq (by ac_rfl)

theorem Peak.origin_parallel_slots (h : Peak p p z) (hh : a (z-1)<2*(slots p p z+1)) :
    a (z-1)*K p (p*z)<4*Q p z := by
  have hp := h.pair.left.large
  have hz := Nat.zero_lt_of_lt h.base
  have ht := pitch_pos hp (Nat.mul_pos (Nat.zero_lt_of_lt hp) hz)
  have hv := Nat.mul_lt_mul_of_pos_right hh ht
  have hu : slots p p z*K p (p*z)≤Q p z := by
    rw [slots,G,C,L,Nat.gcd_self,Nat.lcm_self,Nat.mul_assoc]
    exact le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)
  have hw : K p (p*z)≤Q p (p*z) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp) hz))
    rw [pitch hp (Nat.mul_pos (Nat.zero_lt_of_lt hp) hz),quot]
    exact Nat.le_of_dvd (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp)
      (Nat.mul_pos (Nat.zero_lt_of_lt hp) hz)))
      (by rw [←multiplier_eq (Nat.mul_pos (Nat.zero_lt_of_lt hp)
        (Nat.mul_pos (Nat.zero_lt_of_lt hp) hz))];exact Nat.dvd_mul_left ..)
  have := h.loss
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_parallel_slots
#print axioms A211384Rounding.Peak.origin_parallel_row
