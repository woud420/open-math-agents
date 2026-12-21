import A211384Track22FiniteReturnSlopeFloor

/-!
# An exact formula for the pitch increment and excess
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The odd step and the new pitch count the full increase exactly. -/
def returnBalance (i : Nat) :=
  returnStep i+
    ((a (2*i+1)+modulus (2*(i+1))
      - (Q 2 i+returnStep i)*a (i+1))/modulus (2*(i+1)))*K 2 (i+1)

theorem return_balance_exact (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1)) :
    Q 2 (i+1)=Q 2 i+returnBalance i := by
  have hu := modulus_pos (2*(i+1))
  have h₁ := gap (by omega : 2*i+1≤2*(i+1))
  have h₂ := step_le (by omega : 3≤2*(i+1))
  rw [show 2*(i+1)-1=2*i+1 by omega] at h₂
  obtain ⟨m,h₃,_⟩ := return_step_floor hi hh
  have h₄ := Nat.mul_le_mul_right (a (i+1)) (Nat.le_of_eq h₃.symm)
  rw [Nat.add_mul,Nat.add_mul,quot, Nat.mul_assoc m,
    pitch (by decide) (by omega)] at h₄
  have h₅ := Nat.mul_le_mul_right (a (i+1)) (Nat.le_of_eq h₃)
  rw [Nat.add_mul,Nat.add_mul,quot, Nat.mul_assoc m,
    pitch (by decide) (by omega)] at h₅
  let s := a (2*i+1)+modulus (2*(i+1))
      - (Q 2 i+returnStep i)*a (i+1)
  have ht : s / modulus (2*(i+1))=m := by
    apply Nat.div_eq_of_lt_le
    · unfold s
      rw [Nat.add_mul]
      omega
    unfold s
    rw [Nat.add_mul,Nat.succ_mul m]
    omega
  rw [h₃,returnBalance,←Nat.add_assoc]
  unfold s at ht
  rw [ht]

end A211384Rounding
#print axioms A211384Rounding.return_balance_exact
