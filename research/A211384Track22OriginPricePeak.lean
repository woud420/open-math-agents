import A211384Track22OriginPriceLeft
import A211384Track22Residual

/-!
# A symmetric cost and a quadratic lower bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem PriceJump.swap (h : PriceJump q p z) (hz : 0<z) (hp : 0<p) :
    PriceJump p q z := by
  unfold PriceJump at *
  rw [slots_swap] at h
  apply Nat.lt_of_mul_lt_mul_right (a:=Q q z)
  have ht := Nat.mul_lt_mul_of_pos_right h (q_pos hp hz)
  rw [Nat.mul_right_comm _ (a z),Nat.mul_assoc _ (Q q (p*z)),←ratio_swap hz] at ht
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem Peak.price (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) : PriceJump p q z := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact h.price_left hz hs hf hj
  refine PriceJump.swap (h.symm.price_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega))
    (by rwa [slots_swap])) (by omega) (by have := h.pair.left.large;omega)
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs

theorem Peak.price_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    4*Q p z*a (z-1)^2<5*Q p (q*z)*a z := by
  have hy := step_base_size (by omega : 26≤z)
  have ha := h.price hz hs hf (by omega)
  unfold PriceJump at ha
  let J := slots p q z
  let Y := a (z-1)
  have h₁ : Y*(Y+1+3*J)≤5*J*(Y+2) := by
    have ht := Nat.mul_le_mul_left Y (by unfold Y J; omega : Y+1+3*J≤5*J+2)
    rw [Nat.mul_add Y (5*J),Nat.mul_comm Y (5*J),Nat.mul_comm Y 2] at ht
    rw [Nat.mul_add (5*J),Nat.mul_comm (5*J) 2]
    have : Y≤2*J+1 := by unfold Y J; omega
    have : 2≤J := by unfold J;omega
    omega
  have ht := Nat.mul_lt_mul_of_pos_left ha (by unfold Y;omega : 0<Y)
  rw [←Nat.mul_assoc Y _ (a z),←Nat.mul_assoc Y (a (z-1)+1+_)] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=J*(Y+2))
  rw [Nat.pow_two]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by unfold J Y;ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)) (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.PriceJump.swap
#print axioms A211384Rounding.Peak.price
#print axioms A211384Rounding.Peak.price_high
