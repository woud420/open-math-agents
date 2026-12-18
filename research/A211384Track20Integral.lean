import A211384Track20Decide

/-!
# An exact divisibility obstruction when the quotient changes
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {L K X Y T : ℕ}

theorem residual (hy : 0<Y) (hh : Y<X) (hk : 0<K) (he : L*Y+T=K*X)
    (ha : T<K+K.gcd Y) (hb : K<T+K.gcd Y) :
    T=K ∧ (X=Y+1 ∧ L=K ∨
      ∃ w, 0<w ∧ X=Y+1+missing Y K*w ∧ L=K+missing K Y*w) := by
  have h₀ : K.gcd Y∣K := Nat.gcd_dvd_left ..
  have h₁ : K.gcd Y∣Y := Nat.gcd_dvd_right ..
  have h₂ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h₁ L)).mp
    (show K.gcd Y∣L*Y+T by rw [he];exact dvd_mul_of_dvd_left h₀ _)
  have h₃ : T=K := by
    rcases lt_trichotomy K T with h|h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₂ h₀)
      omega
    · exact h.symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₀ h₂)
    omega
  refine ⟨h₃,?_⟩
  have ht : K*(X-1)=L*Y := by rw [Nat.mul_sub,mul_one];omega
  have h₄ : missing Y K∣X-1-Y := by
    apply Nat.dvd_sub
    · exact (lift_iff hy).mp (by rw [ht];exact dvd_mul_left ..)
    exact (lift_iff hy).mp (dvd_mul_left ..)
  obtain ⟨w,hw⟩ := h₄
  have h₅ : X=Y+1+missing Y K*w := by omega
  have h₆ : K*missing Y K=missing K Y*Y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left Y hk)
    rw [mul_left_comm,←mul_assoc (K.gcd Y),missing,missing,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.gcd_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have h₇ : L=K+missing K Y*w := by
    apply Nat.eq_of_mul_eq_mul_right hy
    rw [←ht,show X-1=Y+missing Y K*w by omega,mul_add,←mul_assoc K,
      h₆,add_mul,mul_right_comm (missing K Y)]
  by_cases hz : w=0
  · rw [hz,mul_zero] at h₇ h₅
    exact .inl ⟨by omega,by omega⟩
  exact .inr ⟨w,by omega,h₅,h₇⟩

end A211384Track20
#print axioms A211384Track20.residual
