import A211384Track22TopScale

/-!
# A simultaneous reset imposes a quadratic cost in the top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.combined (h : Crossing p q z) (hs : share p q z b)
    (hm : m≤slots p q z+1) :
    m*(burden p z b*a (q*(z-1))+a (p*(z-1))*burden q z b)≤
      a (p*(z-1))*a (q*(z-1)) := by
  apply Nat.le_of_mul_le_mul_left _ h.gpos
  rw [Nat.mul_left_comm (G ..) m]
  exact Nat.le_trans (Nat.mul_le_mul hm hs)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ h.available)

theorem Crossing.base_cost (h : Crossing p q z) (hs : share p q z (a (z-1)+2))
    (hf : (test p q z).fits (proposal a z 1 z)) (hm : m≤slots p q z+1) :
    4*(m*m)*G p q z*a (z-1)<H p q z*a z := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have h₁ := positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<z-1))
  have h₂ := positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z-1))
  have h₃ := h.combined hs hm
  obtain ⟨_,_,hu,hv⟩ := h.triple_reset hs hf
  have h₄ := share_square h₁ h₂ (c:=1)
    (by rw [Nat.one_mul];exact h₃ :
    m*(burden p z (a (z-1)+2)*a (q*(z-1))+a (p*(z-1))*burden q z (a (z-1)+2))≤
      1*(a (p*(z-1))*a (q*(z-1))))
  rw [Nat.one_mul] at h₄
  have fee (i : Nat) (he : a (i*z)=modulus (i*z)) :
      Q i z*a (z-1)≤burden i z (a (z-1)+2) := by
    rw [reset_quotient he,burden]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left ..)
  have h₅ := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (fee p hu) (fee q hv))) h₄
  rw [←quot p (z-1),←quot q (z-1),Nat.mul_mul_mul_comm (Q p z),
    Nat.mul_mul_mul_comm (Q p (z-1)),←Nat.mul_assoc] at h₅
  have ha := Nat.le_of_mul_le_mul_right h₅ (Nat.mul_pos (positive (by omega : 0<z-1))
    (positive (by omega : 0<z-1)))
  have hh := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_add_of_pos_right (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)))) h.gpos)
    h.reserve
  have hl := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (G p q z)
    (Nat.mul_le_mul_right (a (z-1)) ha)) hh
  apply Nat.lt_of_mul_lt_mul_right (a:=Q p z*Q q z)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hl (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Crossing.combined
#print axioms A211384Rounding.Crossing.base_cost
