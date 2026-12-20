import A211384Track22FiniteSquareSlotTangent

/-!
# Controlling either side with the improved previous row estimate
-/
namespace A211384Rounding
open private slot_cancel from A211384Track22FiniteSquareSlotTangent

variable {p q z : ℕ}

def CreditPrice (p q z : Nat) :=
  4*slots p q z*Q p z*(a (z-1)+2)^2 <
    (a (z-1)+4+2*slots p q z)*Q p (q*z)*a z

theorem Peak.credit_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hlp : SlotCredit p q z) : CreditPrice p q z := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  let U := (test p q z).first (a (z-1)+2)
  have hu : 2*K p z≤U := by
    apply Nat.le_of_not_lt
    intro ht
    have := (h.step_first (by omega) (.inl hs) hf ht).1
    omega
  have ha : T p q z*ridgePrice (a (p*z-1)) (a (q*z-1)) (K p z) (K q z) U <
      G p q z*previousRow p q z*(U-K p z) := hs.2.1 hu
  have hx : a (p*z-1)<U*(a (z-1)+2) := step_side_above hp hb hg
  have ht : previousRow p q z≤Q p (q*z)*K q z*a z := by
    rw [←reset_quotient hr,Nat.mul_assoc (Q p (q*z)),quot,quot,←Nat.mul_assoc p q]
    exact hc.previous_bound
  rw [Nat.mul_assoc (G ..)] at ha
  have h₁ := slot_cancel hlp (positive (by
    have := lt_index hc.hp (by omega : 0<z);omega : 0<p*z-1)) (area_scale hc.gpos hc.available ha) ht
  have h₂ := step_base_size (by omega : 26≤z)
  have h₃ := slot_credit_bound (by omega) hj (Nat.le_of_lt hx) (by omega) h₁
  unfold CreditPrice
  rw [reset_quotient hl]
  apply Nat.lt_of_mul_lt_mul_right (a:=U-K p z)
  rw [show 4*slots p q z*K p z*(a (z-1)+2)^2*(U-K p z)=
    slots p q z*(4*K p z*(U-K p z))*(a (z-1)+2)^2 by ac_rfl]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price_square hu)))
    (Nat.lt_of_lt_of_le h₃ (Nat.le_of_eq (by ac_rfl)))

theorem CreditPrice.swap (h : CreditPrice q p z) (hz : 0<z) (hp : 0<p) :
    CreditPrice p q z := by
  unfold CreditPrice at *
  rw [slots_swap] at h
  apply Nat.lt_of_mul_lt_mul_right (a:=Q q z)
  have ht := Nat.mul_lt_mul_of_pos_right h (q_pos hp hz)
  rw [Nat.mul_right_comm _ (a z),Nat.mul_assoc _ (Q q (p*z)),←ratio_swap hz] at ht
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem Peak.credit_price (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hl : SlotCredit p q z) : CreditPrice p q z := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact h.credit_left hz hs hf hj hl
  refine CreditPrice.swap (h.symm.credit_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega))
    (by rwa [slots_swap]) hl.swap) (by omega) (by have := h.pair.left.large;omega)
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs

end A211384Rounding
#print axioms A211384Rounding.Peak.credit_price
