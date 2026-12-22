import A211384Track22FinitePowerProductTransfer

/-!
# A square root interval of forced quotients

The strict inequality (X+d)(A−J)<(X+h)A gives
d≤h+1 when (X+1)J≤A and h<X. In the exceptional
residue case (h+1)J=X it gives d≤h instead.
-/

namespace A211384Rounding.PowerLoss

variable {X J A d h B : ℕ}

theorem excess_upper (hs : h+1 < X)
    (hl : (X+1)*J ≤ A)
    (hstrict : (X+d)*(A-J)<(X+h)*A) : d ≤ h+1 := by
  by_contra! hd
  have h₁ := (Nat.mul_le_mul_right (A-J) (show X+h+2 ≤ X+d by omega)).trans_lt hstrict
  have h₂ : (X+h+2)*J ≤ 2*A := calc
    _ ≤ (2*(X+1))*J := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hl
  rw [Nat.mul_sub,Nat.add_mul  _ 2] at h₁
  omega

theorem cube_excess_zero (hx : 3 ≤ X) (hA : X*X ≤ A)
    (hj : 2 ≤ J) (hj' : J ≤ X) (hl : (X+1)*J ≤ A)
    (hs : h+1 < X) (hh : 0 < h) (he : (h+1)*(h-1) < X)
    (hc : (X+h)*J ≡ 1 [MOD X-1]) (ht : X ∣ d*J)
    (hstrict : (X+d)*(A-J)<(X+h)*A) : d=0 := by
  have hd := excess_upper hs hl hstrict
  by_contra! hne
  obtain ⟨h₁,h₂⟩ := excess_small hx hj hj' hh hs (Nat.pos_of_ne_zero hne)
    ((Nat.mul_le_mul_right _ hd).trans_lt he) hc ht
  rw [show d=h+1 by omega,←Nat.add_assoc,Nat.mul_sub,Nat.add_mul _ 1,Nat.one_mul] at hstrict
  have h₃ : (X+h+1)*J ≤ A := calc
    _ ≤ (X*(h+1))*J := by
      have := Nat.mul_le_mul_left X (show 2 ≤ h+1 by omega)
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ A := by rw [Nat.mul_assoc,h₁];exact hA
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_excess_zero
