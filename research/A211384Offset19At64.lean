import A211384Bit19After

/-!
# The ternary row at a binary drop at 64 times a prime
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem row64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1)) :
    2^128<32*q ∧ (mult 3 (32*q)=32 ∨ mult 3 (32*q)=40 ∨ mult 3 (32*q)=48) ∧
    5≤ mult 2 (16*q) ∧ (mult 2 (16*q)).Coprime 14 := by
  obtain ⟨_,hb,_,_,hc⟩ := at64 A211384Bit19.four hq hv hw
  have hq₀ := hq.two_le
  have hl := low_double (by omega : 7≤64*q) hv
  have ha : a (128*q)=56*a (32*q) := by
    rw [show 128*q=2*(64*q) by omega,mult_eq 2 (64*q),hv,hb]
    ring
  have hx : a (32*q)=360*mult q 32 := by
    rw [mul_comm 32 q,mult_eq q 32,show a 32=360 by decide +kernel,mul_comm]
  have hu : 2^128<32*q := by
    by_contra! ht
    have := A211384Universal.Budget.effective (m:=32*q) (z:=128*q) (by omega) ht (by omega)
    omega
  have h₀ := term_dvd (dvd_mul_right 96 q)
  have h96 : a 96=25920 := by
    rw [←table_eq 96 (by decide) (by decide)]
    decide +kernel
  rw [h96,show 96*q=3*(32*q) by omega,mult_eq 3 (32*q),hx] at h₀
  have h₁ : 8∣mult 3 (32*q)*mult q 32 := by
    rw [←mul_assoc, mul_comm _ 360,mul_assoc] at h₀
    omega
  have h₂ : 8∣mult 3 (32*q) := by
    have hm := ((hc.of_dvd_right (show 2∣14 by decide)).symm.pow_left 3)
    exact hm.dvd_of_dvd_mul_right h₁
  have h₃ := increasing (show 64*q<3*(32*q) by omega)
  have h₄ := increasing (show 3*(32*q)<128*q by omega)
  rw [hb,mult_eq 3 (32*q)] at h₃
  rw [ha,mult_eq 3 (32*q)] at h₄
  have hy := Nat.lt_of_mul_lt_mul_right h₃
  have hz := Nat.lt_of_mul_lt_mul_right h₄
  have hs : 5≤ mult 2 (16*q) := by
    by_contra! h
    have hh := after_small (by omega : 600≤16*q) (by omega)
    rw [show 2*(16*q)=32*q by omega] at hh
    have hg : mult 2 (32*q)=28 := Nat.eq_of_mul_eq_mul_right (pos (32*q) (by omega))
      (by rw [←mult_eq,show 2*(32*q)=64*q by omega,hb])
    rw [hg] at hh
    omega
  have he : mult 2 (16*q) ∣ 5*mult q 32 := by
    obtain ⟨k,hk⟩ := term_dvd (dvd_mul_right 16 q)
    have hh := mult_eq 2 (16*q)
    rw [show 2*(16*q)=32*q by omega,hx,hk,show a 16=72 by decide +kernel,←mul_assoc,
      mul_comm _ 72,mul_assoc] at hh
    exact ⟨k,by omega⟩
  exact ⟨hu,by omega,hs,((show Nat.Coprime 5 14 by decide).mul_left hc).of_dvd_left he⟩

end A211384Offset19
#print axioms A211384Offset19.row64
