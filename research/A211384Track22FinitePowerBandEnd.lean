import A211384Track22FinitePowerBandChain

/-!
# Comparing the two endpoint quotients without a width assumption

Let X=Y+1, uk=Yc, v(kX+D)=Y(XH+1), 0<c≤H. The signed difference
uH−vc cannot be negative. Indeed that would force k>HD≥H, so
u<X. But multiplying the two products by H and c would give
cvD+kX ≤ uk, an impossibility.
-/

namespace A211384Rounding.PowerLoss

variable {X Y H c u v k D : ℕ}

structure Balance (X Y H c u v k D : ℕ) : Prop where
  step : X = Y+1
  pos : 0 < Y
  left_pos : 0 < c
  le : c ≤ H
  growth : 0 < D
  left : u*k = Y*c
  right : v*(k*X+D) = Y*(X*H+1)

theorem Balance.positives (b : Balance X Y H c u v k D) :
    0 < u ∧ 0 < k ∧ 0 < v ∧ 0 < H := by
  have hu : 0 < u*k := by rw [b.left];exact Nat.mul_pos b.pos b.left_pos
  have hv : 0 < v*(k*X+D) := by rw [b.right];exact Nat.mul_pos b.pos (Nat.succ_pos _)
  exact ⟨Nat.pos_of_mul_pos_right hu,Nat.pos_of_mul_pos_left hu,
    Nat.pos_of_mul_pos_right hv,b.left_pos.trans_le b.le⟩

theorem Balance.cross (b : Balance X Y H c u v k D) :
    v*c*(k*X+D) = u*(k*(X*H+1)) := by
  calc
    _ = v*(k*X+D)*c := Nat.mul_right_comm ..
    _ = u*k*(X*H+1) := by rw [b.right,b.left];ring
    _ = _ := Nat.mul_assoc ..

theorem Balance.sign (b : Balance X Y H c u v k D) : v*c ≤ u*H := by
  obtain ⟨hu,hk,_,_⟩ := b.positives
  have hx := b.step
  have hy := b.pos
  have hD := b.growth
  by_contra! h
  have h₁ := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < k*X+D)
  rw [b.cross,Nat.mul_assoc u] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_left h₁
  have h₃ : H*D < k := by nlinarith only [h₂]
  have h₄ : H ≤ H*D := Nat.le_mul_of_pos_right H hD
  have h₅ := Nat.mul_lt_mul_of_pos_left (b.le.trans_lt (h₄.trans_lt h₃)) b.pos
  rw [← b.left] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_right h₅
  have h₇ := Nat.mul_le_mul_right (k*X+D) (show u*H+1 ≤ v*c from h)
  rw [b.cross] at h₇
  have h₈ := Nat.mul_lt_mul_of_pos_right (show u < X by omega) hk
  nlinarith only [h₈,h₇,Nat.zero_le (u*H*D),Nat.zero_le D]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.Balance.sign
