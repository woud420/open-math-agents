import A211384Bit19PrimeCap

/-!
# Excluding all drops at 121q and 169q
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem cut_divides (hc : Cut p 2 m 2 2 t) (hp : p.Prime) (hm : 0< m) (hd : 8≤p*m)
    (ht : 0<t) (hv : mult 2 (p*m)=2) (hw : 2< mult 2 (p*m-1)) :
    mult p m∣2*t := by
  rcases (drop_two hd hv hw).2.1 with h|h
  · have hh := (hc.weaken hp (by decide) (by decide : 2*1∣2*2)).dvd
      hp hm (by omega) (by decide) ht (by rwa [one_mul]) hv
    rw [one_mul] at hh
    exact hh.trans (dvd_mul_left ..)
  exact hc.dvd hp hm (by omega) (by decide) ht h hv

theorem no121 (hq : q.Prime) (hv : mult 2 (121*q)=2) (hw : 2< mult 2 (121*q-1)) : False := by
  have := hq.two_le
  have hd := low_double (by omega) hv
  have hc : Cut 11 2 (11^1*q) 2 2 1283 := by
    apply Cut.at_power (t:=1) (by decide) hq
    unfold missing mult
    rw [←table_eq (11*(11^1)) (by decide) (by decide),←table_eq (11^1) (by decide) (by decide),
      ←table_eq (2*(11*(11^1))) (by decide) (by decide)]
    decide +kernel
  rw [pow_one] at hc
  rw [show 121*q=11*(11*q) by omega] at hv hw
  have hx := cut_divides hc (by decide) (by omega) (by omega) (by decide) hv hw
  exact small_prime_cap (by omega) (by decide) (by decide +kernel) (by decide) hv hx


theorem no169 (hq : q.Prime) (hv : mult 2 (169*q)=2) (hw : 2< mult 2 (169*q-1)) : False := by
  have := hq.two_le
  have hd := low_double (by omega) hv
  have hc : Cut 13 2 (13^1*q) 2 2 3851 := by
    apply Cut.at_power (t:=1) (by decide) hq
    unfold missing mult
    rw [←table_eq (13*(13^1)) (by decide) (by decide),←table_eq (13^1) (by decide) (by decide),
      ←table_eq (2*(13*(13^1))) (by decide) (by decide)]
    decide +kernel
  rw [pow_one] at hc
  rw [show 169*q=13*(13*q) by omega] at hv hw
  have hx := cut_divides hc (by decide) (by omega) (by omega) (by decide) hv hw
  exact small_prime_cap (by omega) (by decide) (by decide +kernel) (by decide) hv hx

end A211384Bit19
#print axioms A211384Bit19.cut_divides
#print axioms A211384Bit19.no121
#print axioms A211384Bit19.no169
