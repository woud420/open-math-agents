import A211384MidShare
import A211384GrowthTripleSmooth

/-!
# Large quotient losses on both sides of a semiprime
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

set_option maxHeartbeats 30000000 in
theorem prime_floor (he : ¬Decrease N) (hq : 97≤q) (hl : 2*q<N) :
    32 ≤ mult 2 q := by
  by_cases hu : q≤500
  · have h : 31*a q < a (2*q) := sampleCover_sound (δ:=0)
      (xs:=[98,104,116,128,137,145,154,185,220,274,356,500]) (by decide +kernel) hq hu
    rw [mult_eq] at h
    exact Nat.lt_of_mul_lt_mul_right h
  exact (by decide : 32≤512).trans (double_floor (small he) (by omega) hl)

set_option maxHeartbeats 30000000 in
theorem near_floor (he : ¬Decrease N) (hn : 7848≤n) (hl : 2*n<N) :
    2^32 ≤ mult 2 n := by
  by_cases hu : n≤12000
  · have h : (2^32-1)*a n < a (2*n) := sampleCover_sound (δ:=0)
      (xs:=[8139,8644,11129,12000]) (by decide +kernel) hn hu
    rw [mult_eq] at h
    have := Nat.lt_of_mul_lt_mul_right h
    omega
  exact (by decide : (2:ℕ)^32≤2^36).trans (A211384GrowthTriple.high_double he (by omega) hl)

theorem smooth_pair (he : ¬Decrease N) (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 97≤q) (hl : p*q<N) : 7*a (p*q) ≤ 8*a (p*q-1) := by
  have h₀ := prime_floor he hq₀ ((Nat.mul_le_mul_right _ hp.two_le).trans_lt hl)
  have h₁ := Nat.mul_le_mul_right (a (p*q)-a (p*q-1)) h₀
  have h₂ := semiprime_jump he hp hq hl
  omega

theorem peak (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p<q)
    (hd : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r)))
    (hx : x = p*q-1 ∨ 2*(p*q-1)≤x ∧ x<2*(p*q)) :
    (7*2^28)*mult r x < mult r (p*q) := by
  have hq₀ := middle_size hp hq hr hpq hd he
  have hn := all_pair_size hp hq hr hpq hd he
  have hl : 2*(p*q)<2*(p*q*r) := Nat.mul_lt_mul_of_pos_left
    (by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.mul_pos hp.pos hq.pos)) (by decide)
  have ha := smooth_pair he hp hq hq₀ (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=2*a (p*q))
  have ht : mult r (p*q)*(2*a (p*q)) = a (2*(p*q*r)) := by
    rw [mul_left_comm,mult_eq 2,hd,←mult_eq r,mul_comm r]
  rw [ht,mul_assoc (7*2^28),mul_left_comm (7*2^28)]
  have hx' : x<2*(p*q) := by omega
  have hu : r*x < 2*(p*q*r) := by
    rw [←mul_assoc 2,mul_comm r];exact Nat.mul_lt_mul_of_pos_right hx' hr.pos
  have hu' := increasing hu
  rcases hx with h|⟨h,_⟩
  · have hw := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hd
    have hb := Nat.mul_le_mul_right (a (p*q*r-1)) (A211384GrowthTriple.high_double he
      (n:=p*q*r-1) (by omega) (by omega))
    rw [←mult_eq] at hb
    have hc := increasing.monotone (show r*x≤p*q*r-1 by
      rw [h,mul_comm r,Nat.sub_mul];have := hr.pos;omega)
    have hh := increasing (show 2*(p*q*r-1)<2*(p*q*r) by omega)
    have hg : 7*2^28*(2*a (p*q)) ≤ 2^32*a (p*q-1) := by omega
    calc
      _ ≤ mult r x * (2^32*a (p*q-1)) := Nat.mul_le_mul_left _ hg
      _ = 2^32*a (r*x) := by rw [mul_left_comm, mult_eq r, h]
      _ ≤ 2^32*a (p*q*r-1) := Nat.mul_le_mul_left _ hc
      _ < _ := by omega
  have hb := Nat.mul_le_mul_right (a (p*q-1)) (near_floor he (n:=p*q-1) (by omega) (by omega))
  rw [←mult_eq] at hb
  have hc := hb.trans (increasing.monotone h)
  have hg : 7*2^28*(2*a (p*q)) ≤ a x := by omega
  rw [mult_eq] at hu'
  exact (Nat.mul_le_mul_left _ hg).trans_lt hu'

end A211384Short.Mid
#print axioms A211384Short.Mid.prime_floor
#print axioms A211384Short.Mid.near_floor
#print axioms A211384Short.Mid.smooth_pair
#print axioms A211384Short.Mid.peak
