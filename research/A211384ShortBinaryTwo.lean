import A211384ShortBinary

/-!
# Tight divisibility constraints at thirty-two and sixty-four times a prime
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384Universal.Budget A211384GreedyTable.Fifth
variable {q t m : ℕ}

theorem at32 (hq : q.Prime) (hv : mult 2 (32*q)=2)
    (hw : 2 < mult 2 (32*q-1)) (he : ¬Earlier (64*q)) :
    M (32*q)=5*a (16*q) ∧ a (32*q)=10*a (16*q) ∧ mult 2 (32*q-1)=3 ∧
      7∣mult q 16 ∧ ¬5∣mult q 16 := by
  have := hq.two_le
  have hc := cover_pow_prime hq 4
  rw [show mult 2 (2^4)=5 by decide +kernel,show 2^4=16 by decide] at hc
  have h := binary_cover hc (by omega) (by decide)
    (by rwa [show 2*(16*q)=32*q by omega]) (by rwa [show 2*(16*q)=32*q by omega])
    (by rwa [show 4*(16*q)=64*q by omega])
  obtain ⟨ha,hw',hm⟩ := h.2 (by decide)
  have hh := mult_eq 2 (16*q)
  rw [show 2*(16*q)=32*q by omega] at ha hw' hh
  rw [hm] at hh
  have hd := term_dvd (dvd_mul_right 64 q)
  have hb : a 64=70*a 16 := by
    rw [←table_eq 64 (by decide) (by decide),←table_eq 16 (by decide) (by decide)]
    decide +kernel
  rw [hb,show 64*q=2*(32*q) by omega,mult_eq 2 (32*q),hv,hh,mul_comm 16 q,
    mult_eq q 16,←mul_assoc,←mul_assoc] at hd
  have := Nat.dvd_of_mul_dvd_mul_right (pos 16 (by decide)) hd
  have ht : TwoBases 2 q 16 := raised Nat.prime_two hq 4
  have hg := top_eq ht
  rw [show 2*q*16=32*q by omega,show q*16=16*q by omega] at hg
  have hh' := Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<16*q))
    (show top 2 q 16*a (16*q)=5*a (16*q) by omega)
  unfold top missing at hh'
  rw [show mult 2 16=5 by decide +kernel] at hh'
  have hd' := Nat.mul_div_cancel' (Nat.gcd_dvd_left 5 (mult q 16))
  rw [hh'] at hd'
  refine ⟨by omega,by omega,hw',by omega,?_⟩
  intro hx
  have := Nat.dvd_gcd (dvd_refl _) hx
  omega

theorem at64 (hq : q.Prime) (hv : mult 2 (64*q)=2)
    (hw : 2 < mult 2 (64*q-1)) (he : ¬Earlier (128*q)) :
    (a (64*q)=14*a (32*q) ∨ a (64*q)=28*a (32*q)) ∧
      9∣mult q 32 ∧ ¬7∣mult q 32 := by
  have := hq.two_le
  have hc := cover_pow_prime hq 5
  rw [show mult 2 (2^5)=14 by decide +kernel,show 2^5=32 by decide] at hc
  have hv' : mult 2 (2*(32*q))=2 := by rwa [show 2*(32*q)=64*q by omega]
  have hw' : 2 < mult 2 (2*(32*q)-1) := by rwa [show 2*(32*q)=64*q by omega]
  have hh := half_nine (by omega) hv' (by rwa [show 4*(32*q)=128*q by omega])
  have hg : mult 2 (32*q)∣28 := by
    rcases hc.ratio (by omega) hv' hw' with ⟨_,hd⟩|⟨_,_,_,_,hd⟩
    · exact hd.trans (by decide)
    exact hd
  have hl : mult 2 (32*q)=14 ∨ mult 2 (32*q)=28 := by
    obtain ⟨b,hb⟩ := hg
    by_cases hb' : b≤3
    · interval_cases b <;> omega
    have := Nat.mul_le_mul_left (mult 2 (32*q)) (show 4≤b by omega)
    omega
  have hy := mult_eq 2 (32*q)
  rw [show 2*(32*q)=64*q by omega] at hy
  have hd := term_dvd (dvd_mul_right 128 q)
  have hb : a 128=252*a 32 := by
    rw [←table_eq 128 (by decide) (by decide),←table_eq 32 (by decide) (by decide)]
    decide +kernel
  rw [hb,show 128*q=2*(64*q) by omega,mult_eq 2 (64*q),hv,hy,mul_comm 32 q,
    mult_eq q 32,←mul_assoc,←mul_assoc] at hd
  have hd' := Nat.dvd_of_mul_dvd_mul_right (pos 32 (by decide)) hd
  have ht : TwoBases 2 q 32 := raised Nat.prime_two hq 5
  have hg' := top_eq ht
  rw [show 2*q*32=64*q by omega,show q*32=32*q by omega] at hg'
  have hx := half_modulus (by omega) hv' hw' (by rwa [show 4*(32*q)=128*q by omega])
  rw [show 2*(32*q)=64*q by omega,hg'] at hx
  have hh' := Nat.le_of_mul_le_mul_right hx.1 (pos _ (by omega : 0<32*q))
  unfold top missing at hh'
  rw [show mult 2 32=14 by decide +kernel] at hh'
  have hr := Nat.mul_div_cancel' (Nat.gcd_dvd_left 14 (mult q 32))
  have hu := Nat.mul_le_mul_left (Nat.gcd 14 (mult q 32)) hh'
  have hv'' := Nat.gcd_pos_of_pos_left (mult q 32) (by decide : 0<14)
  refine ⟨?_,?_,?_⟩
  · rcases hl with h|h <;> rw [h] at hy <;> omega
  · rcases hl with h|h <;> rw [mul_comm q 32,h] at hd' <;> omega
  intro h
  have := Nat.dvd_gcd (by decide : 7∣14) h
  omega

end A211384Short
#print axioms A211384Short.at32
#print axioms A211384Short.at64
