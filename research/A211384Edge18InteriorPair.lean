import A211384Edge18Sparse
import A211384Dual18Last

/-!
# A shared multiple strictly between a first low index and its double
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem obstruct (hl : FirstLow d) (hv : mult 2 d=2)
    (hx : d<x) (hx' : x<2*d) (hm : M d∣a x) : False := by
  have h := first_exact hl hv
  rw [←h] at hm
  obtain ⟨k,hk⟩ := hm
  have h₁ := increasing hx
  have h₂ := increasing hx'
  rw [mult_eq 2 d,hv] at h₂
  rw [hk] at h₁ h₂
  have hi : 1<k := Nat.lt_of_mul_lt_mul_left (by rwa [mul_one])
  have hu : k<2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm _ 2])
  omega

theorem two_bases_cut (h : TwoBases p q m) (hl : FirstLow (p*q*m))
    (hv : mult 2 (p*q*m)=2) (hx : p<x) (hx' : x<2*p)
    (ho : a (p*m)∣a (x*m)) (hn : 0<q*m) : False := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hx hn
  have h₂ := Nat.mul_lt_mul_of_pos_right hx' hn
  rw [←mul_assoc,←mul_assoc] at h₁ h₂
  rw [mul_assoc 2 p, mul_assoc 2] at h₂
  apply obstruct hl hv h₁ h₂
  rw [h.exact_lcm]
  apply Nat.lcm_dvd
  · apply ho.trans
    apply term_dvd
    rw [mul_right_comm]
    exact dvd_mul_right ..
  apply term_dvd
  rw [mul_assoc]
  exact dvd_mul_left ..

theorem first125 (hl : FirstLow (125*q)) (hq : q.Prime) (hv : mult 2 (125*q)=2) :
    False := by
  have h : TwoBases 5 q 25 := A211384Universal.Budget.raised (by decide : Nat.Prime 5) hq 2
  rw [show 125*q=5*q*25 by omega] at hl hv
  apply two_bases_cut h hl hv (x:=8) (by decide) (by decide) _ (Nat.mul_pos hq.pos (by decide))
  rw [←table_eq (5*25) (by decide) (by decide),←table_eq (8*25) (by decide) (by decide)]
  decide +kernel

theorem first128 (hl : FirstLow (128*q)) (hq : q.Prime) (hv : mult 2 (128*q)=2) :
    False := by
  have h : TwoBases 2 q 64 := A211384Universal.Budget.raised Nat.prime_two hq 6
  rw [show 128*q=2*q*64 by omega] at hl hv
  apply two_bases_cut h hl hv (x:=3) (by decide) (by decide) _ (Nat.mul_pos hq.pos (by decide))
  rw [←table_eq (2*64) (by decide) (by decide),←table_eq (3*64) (by decide) (by decide)]
  decide +kernel

end A211384Edge18
#print axioms A211384Edge18.obstruct
#print axioms A211384Edge18.two_bases_cut
#print axioms A211384Edge18.first125
#print axioms A211384Edge18.first128
