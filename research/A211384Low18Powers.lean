import A211384Edge18Supply
import A211384MidRatio

/-!
# The first loss at eight and sixteen times a prime
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}

theorem first_twice_gap (hl : FirstLow (2*m)) : 28*a m < a (4*m) := by
  have hd := hl.large
  rcases le_total m (2^128) with hm|hm
  · have := forty_three (by omega) hm
    have := pos m (by omega)
    omega
  exact first_gap hm hl (A211384Edge18.progression m hm)

theorem first_twice_modulus (hl : FirstLow (2*m)) : 28*a m < 9*M (2*m) := by
  have h₀ := first_twice_gap hl
  rw [show 4*m=2*(2*m) by omega] at h₀
  exact h₀.trans_le (three_jump hl.1 hl.2.1 hl.prev).2.2

theorem first_eight (hq : q.Prime) : ¬FirstLow (8*q) := by
  intro hl
  have h₀ := hq.pos
  have hc := cover_pow_prime hq 2
  rw [show mult 2 (2^2)=3 by decide,show 2^2=4 by decide] at hc
  rw [show 8*q=2*(4*q) by omega] at hl
  have := first_twice_modulus hl
  have := Nat.le_of_dvd (by have := pos (4*q) (by omega);omega : 0<3*a (4*q))
    (hc.modulus (by omega))
  omega

/-- At 16q the first loss would force a(32q)=36a(8q) and an odd quotient a(8q)/18. -/
theorem first_sixteen (hq : q.Prime) (hl : FirstLow (16*q)) :
    M (16*q)=4*a (8*q) ∧ a (16*q)=12*a (8*q) ∧ a (32*q)=36*a (8*q) ∧
    mult 2 (16*q-1)=4 ∧ 90∣a (8*q) ∧ ¬36∣a (8*q) := by
  have h₀ := hq.pos
  have hc := cover_pow_prime hq 3
  rw [show mult 2 (2^3)=4 by decide +kernel,show 2^3=8 by decide] at hc
  rw [show 16*q=2*(8*q) by omega] at hl
  have hj := first_twice_modulus hl
  have ha := pos (8*q) (by omega)
  have hb := Nat.le_of_dvd (by omega : 0<4*a (8*q)) (hc.modulus (by omega))
  have hx := first_twice_gap hl
  have hy := (three_jump hl.1 hl.2.1 hl.prev).2.2
  rw [show 4*(8*q)=2*(2*(8*q)) by omega] at hx
  have hw := hl.2.1
  have ht := mult_eq 2 (2*(8*q))
  have hg := (three_jump hl.1 hl.2.1 hl.prev).2.1
  have hw' : mult 2 (2*(8*q))=3 := by
    by_contra! he
    have := Nat.mul_le_mul_right (a (2*(8*q))) (show mult 2 (2*(8*q))≤2 by omega)
    omega
  rw [hw'] at ht
  have hd := hc.modulus (by omega)
  have hn : M (2*(8*q))=4*a (8*q) := by
    by_contra! he
    obtain ⟨b,hb⟩ := hd
    have hh : 2 ≤ b := by by_contra! he';interval_cases b <;> simp at hb <;> omega
    have := Nat.mul_le_mul_left (M (2*(8*q))) hh
    omega
  have ha' : a (2*(8*q))=3*M (2*(8*q)) := by
    obtain ⟨b,hb⟩ := modulus_dvd (by omega : 3≤2*(8*q))
    have hb' : b≤3 := by
      apply Nat.le_of_mul_le_mul_left _ (modulus_pos (by omega : 3≤2*(8*q)))
      rw [←hb,mul_comm _ 3];exact hg
    interval_cases b <;> omega
  have hd₁ := (by decide +kernel : 360 ∣ a 32).trans (term_dvd (dvd_mul_right 32 q))
  have hd₂ := (by decide : 18 ∣ a 8).trans (term_dvd (dvd_mul_right 8 q))
  rw [show 2*(2*(8*q))=32*q by omega] at ht
  have hprev := hl.prev
  have hi := increasing (show 2*(2*(8*q)-1)<32*q by omega)
  have hj' := greedy (2*(8*q)) (by omega)
  have hu : mult 2 (2*(8*q)-1)=4 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (a (2*(8*q)-1)) (show 5 ≤ mult 2 (2*(8*q)-1) by omega)
    rw [←mult_eq] at hh
    omega
  rw [show 16*q=2*(8*q) by omega]
  refine ⟨hn,by omega,by omega,hu,?_,?_⟩
  · have : 10∣a (8*q) := by omega
    exact Nat.lcm_dvd this hd₂
  intro hd₃
  have hd₃ : 72 ∣ 2*a (8*q) := Nat.mul_dvd_mul_left _ hd₃
  have hq' : TwoBases 2 q 8 := A211384Universal.Budget.raised Nat.prime_two hq 3
  have hD : M (2*(8*q)) ∣ 2*a (8*q) := by
    rw [show 2*(8*q)=2*q*8 by omega,hq'.exact_lcm,show q*8=8*q by omega]
    exact Nat.lcm_dvd (by rwa [show a (2*8)=72 by decide +kernel]) (dvd_mul_left ..)
  have := Nat.le_of_dvd (by omega : 0<2*a (8*q)) hD
  omega

end A211384Low18
#print axioms A211384Low18.first_eight
#print axioms A211384Low18.first_sixteen
