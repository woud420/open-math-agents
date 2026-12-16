import A211384GrowthTripleHighWide

/-!
# Uniform stronger bound for any two primes above three
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

theorem wide_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p<q)
    (hp' : 5≤p) (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    2^63 * common p q r < cost p q r := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hs := pair_size hp hq hr hpq hv he
  obtain ⟨k,hk,hl,hu⟩ := ratio_scale hp.pos hr.pos hpq hs hn
  have ha := charge hp hq hr he (by omega) hv
  have ho : ¬2∣p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hb : 53≤ratio p := by unfold ratio;split_ifs <;> omega
  obtain ⟨hx,hy⟩ := ratio_ok hp hp'
  have h₁ := wide_window hp.two_le hl hr.one_lt hk ho (show 0<X p by unfold X;omega)
    (show 0<4 by decide) (by omega) hx (by unfold X;omega) he ha
  have h₂ := wide_window hp.two_le hl hr.one_lt hk ho (show 0<Y p by unfold Y;omega)
    (show 0<7 by decide) (by omega) hy (by unfold Y;omega) he ha
  have hh' : 2^128 * (common p q r)^2 < (2*cost p q r)^2 := by
    refine wide_overlap he h₁ h₂ hu ?_ ?_ ?_ (common_pos hp.pos q hr.pos)
    · exact Nat.mul_le_mul_right _ (by
        rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ (by unfold X;omega))
    · rw [←mul_assoc,←mul_assoc p,←mul_assoc (Y p),←mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
        (by unfold Y;omega) hk) hr.pos
    rw [←mul_assoc 2,←mul_assoc 2,←mul_assoc (Y p)]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right k
      (show Y p*7 ≤ 2*p*ratio p by
        rw [mul_add] at hy
        omega)).trans_lt (by
          rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left hl (by omega))) hr.pos
  by_contra! h
  have h₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 2
  rw [mul_pow 2 (2^63*_),mul_pow (2^63)] at h₀
  omega
end A211384GrowthTriple
#print axioms A211384GrowthTriple.wide_cost
