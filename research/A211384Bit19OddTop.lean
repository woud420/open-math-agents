import A211384Bit19Interior

/-!
# Removing the full binary part of a reduced numerator
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Universal.Budget

theorem odd_top (h : TwoBases p q m) (he : a (x*q*m)=3*M (p*q*m))
    (hr : a (x*m)=(3*r)*a (p*m)) (hr' : 2∣r) {j : ℕ}
    (ht : mult p m=2^j*k) : top p q m∣k := by
  have hh := hr'.trans (other_top h he hr)
  have hc : (top p q m).Coprime 2 := (top_coprime h).of_dvd_right hh
  have hd := top_dvd p q m
  rw [ht] at hd
  exact (hc.pow_right j).dvd_of_dvd_mul_left hd

theorem no125 (hq : q.Prime) (hv : mult 2 (125*q)=2) (hw : 2< mult 2 (125*q-1)) : False := by
  have := hq.two_le
  have hd := low_double (by omega) hv
  have h : TwoBases 5 q 25 := raised (by decide : Nat.Prime 5) hq 2
  rw [show 125*q=5*q*25 by omega] at hv hw
  have hr : a (8*25)=(3*6)*a (5*25) := by
    rw [←table_eq (5*25) (by decide) (by decide),←table_eq (8*25) (by decide) (by decide)]
    decide +kernel
  obtain ⟨_,he,_⟩ := inside h (by omega) hv hw (x:=8) (by decide) (by decide)
    (hr.symm ▸ dvd_mul_left .. : a (5*25)∣a (8*25))
  have ht : mult 5 25=2^3*49 := by
    unfold mult
    rw [←table_eq (5*25) (by decide) (by decide),←table_eq 25 (by decide) (by decide)]
    decide +kernel
  have hb := Nat.le_of_dvd (by decide : 0<49) (odd_top h he hr (by decide) ht)
  have hh := Nat.mul_le_mul_right (a (q*25)) hb
  rw [top_eq h,mul_assoc 8] at he
  have := eightfold (by omega : 600≤q*25)
  have := pos (q*25) (by omega)
  omega

theorem at128 (hq : q.Prime) (hv : mult 2 (128*q)=2) (hw : 2< mult 2 (128*q-1)) :
    M (128*q)=9*a (64*q) ∧ a (128*q)=18*a (64*q) ∧ a (192*q)=27*a (64*q) ∧
    mult 2 (128*q-1)=3 ∧ 4∣top q 2 64 := by
  have := hq.two_le
  have hd := low_double (by omega) hv
  have h : TwoBases 2 q 64 := raised Nat.prime_two hq 6
  have hl := preceding four (m:=64*q) (by omega) (by rwa [show 2*(64*q)=128*q by omega])
  rw [show 128*q=2*q*64 by omega] at hv hw
  have hr : a (3*64)=(3*4)*a (2*64) := by
    rw [←table_eq (2*64) (by decide) (by decide),←table_eq (3*64) (by decide) (by decide)]
    decide +kernel
  obtain ⟨ha,he,hb⟩ := inside h (by omega) hv hw (x:=3) (by decide) (by decide)
    (hr.symm ▸ dvd_mul_left .. : a (2*64)∣a (3*64))
  have ht : mult 2 64=2^1*9 := by
    unfold mult
    rw [←table_eq (2*64) (by decide) (by decide),←table_eq 64 (by decide) (by decide)]
    decide +kernel
  have hh := odd_top h he hr (by decide) ht
  have dd := other_top h he hr
  have hx := top_eq h
  rw [show 2*q*64=128*q by omega,mul_comm q 64] at hx
  rw [show 2*q*64=128*q by omega] at ha he hb
  rw [show 3*q*64=192*q by omega] at he
  have hw' := Nat.mul_le_mul_right (a (64*q)) hl
  rw [←mult_eq,show 2*(64*q)=128*q by omega,ha,hx,←mul_assoc] at hw'
  have hc := Nat.le_of_mul_le_mul_right hw' (pos _ (by omega))
  have ht' : top 2 q 64=9 := by
    have := Nat.le_of_dvd (by decide : 0<9) hh
    interval_cases top 2 q 64 <;> omega
  rw [ht'] at hx
  exact ⟨hx,by omega,by omega,hb,dd⟩

end A211384Bit19
#print axioms A211384Bit19.no125
#print axioms A211384Bit19.at128
