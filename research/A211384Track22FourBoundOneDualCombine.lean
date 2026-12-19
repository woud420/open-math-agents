import A211384Track22FourBoundOneDualPay

/-!
# Combining one mixed transfer with ordinary square transfers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem dual_mix {X Y Z H : Nat} (g : DualRate p k j m)
    (hb : 0<b) (hz : 0<Z)
    (h₁ : X^2*Z≤b^6*Y) (h₂ : Z^2≤b^2*Y)
    (hh : H≤b^(2*m)*Z^(j+1)) :
    X^(2*(k+1))*H ≤ b^(10*m)*Y^(m-(k+1)) := by
  have h₀ := g.big
  have h₃ := g.pay
  have hv := Nat.pow_le_pow_left h₁ (k+1)
  have hw := Nat.pow_le_pow_left h₂ (m-2*(k+1))
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hv
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hw
  have h₄ : Z^(j+1)≤Z^((k+1)+2*(m-2*(k+1))) :=
    Nat.pow_le_pow_right hz (by omega)
  have h₅ := Nat.le_trans hh (Nat.mul_le_mul_left _ h₄)
  rw [Nat.pow_add] at h₅
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
  rw [Nat.mul_left_comm,←Nat.mul_assoc (X^_),Nat.mul_left_comm (b^(2*m))]
  have h₆ := Nat.mul_le_mul hv hw
  rw [Nat.mul_mul_mul_comm (b^_),←Nat.pow_add,←Nat.pow_add] at h₆
  rw [Nat.mul_left_comm _ (b^(2*m))]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₆)
  rw [←Nat.mul_assoc,←Nat.pow_add,show k+1+(m-2*(k+1))=m-(k+1) by omega]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

theorem dual_end {X Y H : Nat} (g : DualRate p k j m)
    (hb : 0<b) (hy : 0<Y) (h₁ : X^2≤b^5*Y)
    (hh : H≤b^(2*m)*Y^(k+1)) :
    X^(2*(k+1))*H ≤ b^(10*m)*Y^m := by
  have h₀ := g.big
  have h₃ := g.pay
  have hv := Nat.pow_le_pow_left h₁ (k+1)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hv
  apply Nat.le_trans (Nat.mul_le_mul hv hh)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) (Nat.pow_le_pow_right hy (by omega))

end A211384Rounding
#print axioms A211384Rounding.dual_mix
#print axioms A211384Rounding.dual_end
