import A211384Track20Sharp

/-!
# A common divisor identity for every exact interval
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
variable {K X Y : ℕ}

theorem exact_gcd (he : a (k*d)=a (k*(d-1))+K)
    (hv : K=mult k d) (hd : 1≤d) :
    (a (k*d)).gcd (a (k*(d-1)))=K ∧
    (a (k*d)).gcd (a (d-1))=K.gcd (a (d-1)) ∧
    (a d).Coprime (missing (a (d-1)) K) := by
  have h₀ : K*a d=a (k*(d-1))+K := by rw [hv,←mult_eq,←hv];exact he
  have h₁ : K∣a (k*d) := by rw [mult_eq,hv];exact dvd_mul_right ..
  have h₂ : a (d-1)∣a (k*(d-1)) := term_dvd (dvd_mul_left ..)
  have h₃ : a (k*(d-1))=K*(a d-1) := by rw [Nat.mul_sub K,mul_one];omega
  have h₄ : (a (k*d)).gcd (a (k*(d-1)))∣K := by
    have := Nat.dvd_sub (Nat.gcd_dvd_left (a (k*d)) (a (k*(d-1))))
      (Nat.gcd_dvd_right ..)
    rwa [show a (k*d)-a (k*(d-1))=K by omega] at this
  have h₅ := pos d hd
  refine ⟨Nat.dvd_antisymm h₄ (Nat.dvd_gcd h₁ (by rw [h₃];exact dvd_mul_right ..)),
    Nat.dvd_antisymm (Nat.dvd_gcd ((Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((Nat.gcd_dvd_right ..).trans h₂)).trans h₄) (Nat.gcd_dvd_right ..))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans h₁) (Nat.gcd_dvd_right ..)),?_⟩
  have hy : 0<a (d-1) ∨ d=1 := by
    by_cases ht : d=1
    · exact .inr ht
    exact .inl (pos _ (by omega))
  rcases hy with hy|rfl
  · apply Nat.Coprime.of_dvd_right ((lift_iff hy).mp (h₃ ▸ h₂) : missing (a (d-1)) K ∣ a d-1)
    conv_lhs => rw [←Nat.sub_add_cancel h₅]
    simp
  rw [show a 1=1 by decide];simp

end A211384Track20
#print axioms A211384Track20.exact_gcd
