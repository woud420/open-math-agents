import A211384Track22FiniteGreedyOriginStrong
import A211384Track22FiniteSpanGridFour

/-!
# Paying for the two sets of excluded primes with the preceding value
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_fee (hz : 1<z) (hd : 0<d)
    (ht : z^(2*z.primeFactors.card)≤a (Nat.sqrt z)^d)
    (hf : (cornerFee (2*b) z*z^(2*u))^4≤a (z-1)) :
    (2*((Nat.lcmUpto b*Nat.lcmUpto b)^(2*z.log2-1)*
      (originBudget p z u (4*d)*originBudget q z u (4*d))))^2≤a (z-1) := by
  have h₀ := origin_budget_bound (p:=p) (u:=u) hz hd ht
  have h₁ := origin_budget_bound (p:=q) (u:=u) hz hd ht
  have h₂ := term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self hz;omega)
  have h₃ : (originBudget p z u (4*d)*originBudget q z u (4*d))^4≤
      (z^(2*u))^4*a (z-1) := by
    apply le_trans _ (Nat.mul_le_mul_left _ h₂)
    rw [show 4=2*2 by decide,Nat.pow_mul (originBudget .. * _),Nat.mul_pow,
      Nat.mul_comm 2 u,Nat.pow_mul z,←Nat.pow_mul]
    exact origin_two_sides (by rw [←Nat.pow_mul];exact h₀)
      (by rw [←Nat.pow_mul];exact h₁)
  have h₄ : Nat.lcmUpto b*Nat.lcmUpto b≤2^(10*(2*b)) := by
    rw [show 10*(2*b)=10*b+10*b by omega,Nat.pow_add]
    exact Nat.mul_le_mul (tie_lcm_limit _) (tie_lcm_limit _)
  have h₅ : 2*(Nat.lcmUpto b*Nat.lcmUpto b)^(2*z.log2-1)≤cornerFee (2*b) z := by
    rw [cornerFee,Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄ _)
  by_contra! he
  have h₆ := Nat.pow_lt_pow_left he (by decide : 2≠0)
  rw [←Nat.pow_mul,←Nat.mul_assoc,Nat.mul_pow] at h₆
  have h₇ := Nat.mul_le_mul (Nat.pow_le_pow_left h₅ 4) h₃
  rw [←Nat.mul_assoc,←Nat.mul_pow (cornerFee ..)] at h₇
  exact Nat.not_le_of_gt h₆ (le_trans h₇ (by rw [Nat.pow_two (a (z-1))];exact Nat.mul_le_mul_right _ hf))

end A211384Rounding
#print axioms A211384Rounding.origin_fee
