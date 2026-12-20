import A211384Track22OriginScaleSquare

/-!
# A sharp quadratic obstruction for any prime pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.price_square_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    Q p z*a (z-1)^2<Q p (q*z)*a z := by
  have hy := step_base_size (by omega : 26≤z)
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact h.price_square_left hz hs hf (by omega) hh
  have ht := h.symm.price_square_left hz (by
    simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
    rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1))]
    exact hs) ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega))
    (by rw [slots_swap];omega) (by rwa [slots_swap])
  have hp := h.pair.left.large
  have ha := Nat.mul_lt_mul_of_pos_right ht (q_pos (by omega : 0<p) (by omega : 0<z))
  rw [Nat.mul_right_comm _ (a z),←ratio_swap (by omega : 0<z)] at ha
  apply Nat.lt_of_mul_lt_mul_right (a:=Q q z)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ha (Nat.le_of_eq (by ac_rfl)))

theorem Peak.modulus_square_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)^2<modulus z := by
  rw [←(h.step_resets (by omega) (by omega) hs hf).1]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (h.price_square_high hz hs hf hh)
    (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss)))

theorem Peak.price_square_endpoint (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hk : 0<k)
    (hi : k*a z≤Q p (q*z)*a (z-1)) :
    k*Q p z*a (z-1)<Q p (q*z)^2 := by
  have ht := Nat.mul_lt_mul_of_pos_left (h.price_square_high hz hs hf hh) hk
  rw [Nat.mul_left_comm k (Q p (q*z)),Nat.pow_two] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.pow_two]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_trans (Nat.mul_le_mul_left _ hi) (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.Peak.price_square_high
#print axioms A211384Rounding.Peak.modulus_square_high
#print axioms A211384Rounding.Peak.price_square_endpoint
