import A211384GrowthTripleTwinChain

/-!
# Uniformly earlier decreases or severe losses at triples with just one even factor
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

theorem twin_choice (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) (he : ¬Decrease (2*(2*q*r))) :
    24≤q ∧ 1119≤r ∧
    ∃ t s, ¬2∣t ∧ r≤3*t ∧ 20*t≤7*r ∧ ¬2∣s ∧ 7*q≤10*s ∧ 2*s+1<2*q ∧
      (3*amount 2 t q < pairs 2 t q ∨ 3*amount 2 r s < pairs 2 r s ∨
        3*amount 2 r (2*s+1) < pairs 2 r (2*s+1)) := by
  have hq' : 24≤q := by
    by_contra! hh
    exact he (family Nat.prime_two hq hr hq₀ hv (.inl ⟨rfl,by omega⟩))
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have hn' := low_double (by omega) hv
  have hr' : 1119≤r := by
    by_contra! hh
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 2≤2 by decide)
      (show q≤1118 by omega)) (show r≤1118 by omega)
    omega
  have hw := double_floor (small he) (show 500≤2*q*r-1 by omega) (by omega)
  obtain ⟨H,hH,h⟩ := even_upper hq hr hq₀ hv (by omega) (L:=1)
    (by rw [mul_one];exact modulus_product Nat.prime_two hq hr)
  have h₀ : H=1 := by omega
  rw [h₀,one_mul,mul_one] at h
  have ht₀ := Nat.mul_le_mul_right r (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le)
  obtain ⟨t,ho,hi,hj,ht⟩ := shifted_third hr' he (by omega)
  obtain ⟨s,hs,hk,hl,hm⟩ := shifted_half hq'
  refine ⟨hq',hr',t,s,ho,hi,hj,hs,hk,hl,?_⟩
  by_contra! hb
  exact ht.not_ge (chain hq' hr' (by omega) (by omega) he hi hj hk hl hm h hb.1 hb.2.1 hb.2.2)

def BinaryLoss (N : ℕ) : Prop :=
  ∃ x y, 1<x ∧ 1<y ∧ ¬2∣x ∧ ¬2∣y ∧ 2*x*y<N ∧ 3*amount 2 x y < pairs 2 x y

theorem twin_loss (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) : Decrease (2*(2*q*r)) ∨ BinaryLoss (2*(2*q*r)) := by
  by_cases he : Decrease (2*(2*q*r))
  · exact .inl he
  right
  obtain ⟨hq',hr',t,s,ho,hi,hj,hs,hk,hl,h⟩ := twin_choice hq hr hq₀ hqr hv he
  have := hq.eq_two_or_odd
  have := hr.eq_two_or_odd
  rcases h with h|h|h
  · refine ⟨t,q,by omega,by omega,ho,by omega,?_,h⟩
    have := Nat.mul_lt_mul_of_pos_right (show t<2*r by omega) hq.pos
    nlinarith
  · refine ⟨r,s,by omega,by omega,by omega,hs,?_,h⟩
    have := Nat.mul_lt_mul_of_pos_right (show s<2*q by omega) hr.pos
    nlinarith
  refine ⟨r,2*s+1,by omega,by omega,by omega,by omega,?_,h⟩
  have := Nat.mul_lt_mul_of_pos_right hl hr.pos
  nlinarith

end A211384GrowthTriple
#print axioms A211384GrowthTriple.twin_choice
#print axioms A211384GrowthTriple.twin_loss
