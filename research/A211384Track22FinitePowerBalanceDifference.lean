import A211384Track22FinitePowerBandSplit

/-!
# The intrinsic difference for two endpoint quotients

Eliminate the intermediate multiplier c. The nonnegative
integer T=YH−vk is always divisible by gcd(Y,k), and the
amount vD is Y+XT. This gives a gap even when c is large.
-/

namespace A211384Rounding.PowerLoss

variable {X Y H c u v k D : ℕ}

theorem Balance.direct (b : Balance X Y H c u v k D) : v*k ≤ Y*H := by
  apply Nat.le_of_mul_le_mul_right _ b.left_pos
  have h₀ := Nat.mul_le_mul_right k b.sign
  rw [Nat.mul_right_comm v,Nat.mul_right_comm u,b.left,
    Nat.mul_right_comm Y] at h₀
  exact h₀

theorem Balance.price (b : Balance X Y H c u v k D) :
    v*D = Y+X*(Y*H-v*k) := by
  have h₀ := b.right
  have h₁ := Nat.mul_le_mul_left X b.direct
  rw [Nat.mul_sub]
  have h₂ : X*(v*k)+v*D = X*(Y*H)+Y := by
    rw [show X*(v*k)+v*D = v*(k*X+D) by ring,h₀];ring
  omega

theorem Balance.zero (b : Balance X Y H c u v k D) (he : v*k = Y*H) :
    v*D = Y ∧ k = H*D := by
  have h := b.price
  rw [he,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at h
  refine ⟨h,Nat.eq_of_mul_eq_mul_left b.positives.2.2.1 ?_⟩
  rw [he,← h,Nat.mul_comm H,Nat.mul_assoc]

theorem Balance.surplus (b : Balance X Y H c u v k D) :
    Y*(H*D-k) = (Y*H-v*k)*(k*X+D) := by
  have h₀ := b.price
  have h₁ := Nat.sub_add_cancel b.direct
  have h₂ : Y*(H*D) = Y*k+(Y*H-v*k)*(k*X+D) := by
    calc
      Y*(H*D) = (Y*H-v*k+v*k)*D := by rw [h₁,Nat.mul_assoc]
      _ = (Y*H-v*k)*D+k*(v*D) := by ring
      _ = _ := by rw [h₀];ring
  rw [Nat.mul_sub,h₂,Nat.add_sub_cancel_left]

theorem Balance.positive_gap (b : Balance X Y H c u v k D) (hs : v*k < Y*H) :
    k*(Y*H-v*k) < H*D-k := by
  have hk := b.positives.2.1
  have h₀ := Nat.mul_lt_mul_of_pos_left
    (show k*Y < k*X+D by
      have := Nat.mul_lt_mul_of_pos_left (show Y < X by have := b.step;omega) hk
      omega) (Nat.sub_pos_of_lt hs)
  rw [← b.surplus] at h₀
  apply Nat.lt_of_mul_lt_mul_left (a:=Y)
  convert h₀ using 1
  ring

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.Balance.positive_gap
