import A211384Direct25Power
import A211384Track20SquareJump

/-!
# Powers of two one below a power of three

At a prime square predecessor p² with prime power term r^k,
a power-of-three total rise forces r=2 and the rise is three or nine.
The proof is elementary by reduction modulo eight.
-/
namespace A211384Direct25
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23 A211384Direct24
variable {r e j : ℕ}

theorem two_three (hj : j%2=1) (he : 2^j+1=3^e) : j=1 ∨ j=3 := by
  have ht : j=1 ∨ 3≤j := by omega
  rcases ht with h|h
  · exact .inl h
  right
  have h₀ : 8∣2^j := pow_dvd_pow 2 h
  have h₁ : e%2=0 := by
    by_contra! hh
    obtain ⟨m,hm⟩ := (show 2∣e-1 by omega)
    rw [show e=2*m+1 by omega,pow_succ,pow_mul] at he
    have h₂ : (3^2)^m%8=1 := by rw [Nat.pow_mod];norm_num
    omega
  obtain ⟨m,hm⟩ := (show 2∣e by omega)
  rw [hm,mul_comm 2,pow_mul,sq] at he
  have hj₀ : 8≤2^j := Nat.pow_le_pow_right (by decide : 0<2) h
  have h₂ : 1<3^m := by
    by_contra! hh
    have := Nat.mul_le_mul hh hh
    omega
  have h₃ : (3^m-1)*(3^m+1)=2^j := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show 3^m-1∣2^j from h₃ ▸ dvd_mul_right ..)
  obtain ⟨c,_,hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show 3^m+1∣2^j from h₃ ▸ dvd_mul_left ..)
  have h₄ : b<2 ∨ c<2 := by
    by_contra! hh
    have := (show 4∣2^b from pow_dvd_pow 2 hh.1)
    have := (show 4∣2^c from pow_dvd_pow 2 hh.2)
    omega
  have h₂' : 3≤3^m := by nlinarith
  have h₅ : 3^m=3 := by
    rcases h₄ with h|h
    · interval_cases b <;> norm_num at hb <;> omega
    interval_cases c <;> norm_num at hc
    omega
  rw [h₅] at he
  exact Nat.pow_right_injective (by decide : 2≤2) (show 2^j=2^3 by omega)

end A211384Direct25
#print axioms A211384Direct25.two_three
