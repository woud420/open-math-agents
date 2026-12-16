import A211384Edge18Larger
import A211384ShortSevenDescent

/-!
# Using the short interval twice at forty-nine times a prime
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Low18
open A211384Universal.Budget hiding top
variable (h : A211384Six18.window 0 15000)
include h

theorem thirteen (hl : FirstLow d) (hm : 600≤ m) (hu : 13*m≤2*d) :
    784*a m < a (13*m) := by
  let t := (18*m+4)/5
  have ht : 18*m ≤ 5*t ∧ 5*t≤18*m+4 := by unfold t;omega
  have h₁ := short_prior h hm ht.1 hl (by omega)
  have h₂ := short_prior h (m:=t) (by omega) (by omega) hl hu
  omega

theorem seven_force (hl : FirstLow (49*q)) (hq : q.Prime) :
    M (49*q)=100*a (7*q) ∧ a (49*q)=300*a (7*q) ∧ a (98*q)=900*a (7*q) ∧
    mult 2 (49*q-1)=4 ∧ (a (7*q)).Coprime 100 := by
  have hd := hl.large
  have h₀ := thirteen h hl (m:=7*q) (by omega) (by omega)
  have h₁ := increasing (show 13*(7*q)<98*q by omega)
  have ht : TwoBases 7 q 7 := by simpa using raised (by decide : Nat.Prime 7) hq 1
  have hy := top_eq ht
  have hx := A211384Universal.Budget.top_dvd 7 q 7
  have hg : mult 7 7=100 := by
    unfold mult
    rw [←table_eq (7*7) (by decide) (by decide),←table_eq 7 (by decide) (by decide)]
    decide +kernel
  rw [hg] at hx
  rw [show 7*q*7=49*q by omega,show q*7=7*q by omega] at hy
  obtain ⟨R,hR,hR',ha⟩ := first_multiplier hl
  have hh := (three_jump hl.1 hl.2.1 hl.prev).2.2
  rw [show 2*(49*q)=98*q by omega,hy,←mul_assoc] at hh
  have h₂ := Nat.lt_of_mul_lt_mul_right ((h₀.trans h₁).trans_le hh)
  have h₃ : A211384Universal.Budget.top 7 q 7=100 := by
    obtain ⟨b,hb⟩ := hx
    by_cases h : b≤1
    · interval_cases b <;> omega
    have := Nat.mul_le_mul_left (A211384Universal.Budget.top 7 q 7) (show 2≤b by omega)
    omega
  rw [h₃] at hy
  have hv := mult_eq 2 (49*q)
  rw [show 2*(49*q)=98*q by omega] at hv
  have h₄ := Nat.mul_le_mul_right (a (49*q)) hl.2.1
  have h₅ : a (49*q)=300*a (7*q) := by interval_cases R <;> omega
  have h₆ : mult 2 (49*q)=3 := by
    by_contra! e
    have := Nat.mul_le_mul_right (a (49*q)) (show mult 2 (49*q)≤2 by have := hl.2.1;omega)
    omega
  rw [h₆] at hv
  have h₇ : mult 2 (49*q-1)=4 := by
    have hw := hl.prev
    have hj := greedy (49*q) (by omega)
    have hi := increasing (show 2*(49*q-1)<98*q by omega)
    by_contra! e
    have hs := Nat.mul_le_mul_right (a (49*q-1)) (show 5≤ mult 2 (49*q-1) by omega)
    rw [←mult_eq] at hs
    omega
  refine ⟨hy,h₅,by omega,h₇,?_⟩
  unfold A211384Universal.Budget.top missing at h₃
  rw [hg] at h₃
  have h₈ : Nat.Coprime 100 (mult q 7) := by
    have hx := Nat.mul_div_cancel' (Nat.gcd_dvd_left 100 (mult q 7))
    rw [h₃] at hx
    unfold Nat.Coprime
    omega
  rw [show 7*q=q*7 by omega,mult_eq q 7,show a 7=13 by decide +kernel]
  exact h₈.symm.mul_left (by decide)

end A211384Edge18
#print axioms A211384Edge18.thirteen
#print axioms A211384Edge18.seven_force
