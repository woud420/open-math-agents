import A211384Dual18Nine

/-!
# First low indices exclude twenty-seven times a prime

The new sixth-quotient estimate and the cut with its known exact
multiplier eliminate this shape without reference to earlier failures.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem first_twenty_seven_impossible (hl : FirstLow (27*q)) (hq : q.Prime) : False := by
  have hd := hl.large
  have hprev := hl.prev
  have hv : mult 2 (27*q)=3 := by
    have hm := mult_lower (by omega : 0<27*q) 2
    have hx := hl.2.1
    by_contra! hh
    have := (nine_fall hq (.inr rfl) (by omega : mult 2 (27*q)=2)).1
    omega
  have hm := first_sixth hl (m:=9*q) (by omega) (by omega)
  have h := (three_jump hl.1 hl.2.1 hl.prev).2.2
  obtain ⟨R,hR,hR',ha⟩ := A211384Edge18.first_multiplier hl
  have hc : Cut 3 2 (3^2*q) R 3 3 := by
    apply Cut.at_power (t:=1) Nat.prime_three hq
    interval_cases R <;> decide +kernel
  have h₁ := hc.bound Nat.prime_three (by omega) (by omega) (by decide) (by decide)
    (by rwa [show 3*(3^2*q)=27*q by omega]) (by rwa [show 3*(3^2*q)=27*q by omega])
  rw [show 3^2*q=9*q by omega,show 3*(9*q)=27*q by omega] at h₁
  rw [show 6*(9*q)=2*(27*q) by omega] at hm
  have := Nat.le_of_dvd (by have := pos (9*q) (by omega);omega : 0<a (9*q)*3) h₁
  omega

theorem first_ten (hl : FirstLow d) (hm : 600≤ m) (hu : 10*m≤2*d) :
    220*a m < a (10*m) := by
  by_contra! ha
  have h₂ : 2^128 ≤ m := by
    by_contra! hh
    have := A211384Universal.Budget.effective (m:=m) (z:=10*m) hm hh.le (by omega)
    omega
  obtain ⟨t,hp,hr,hx,ht,hs⟩ := A211384AP.MidAP.sample (m:=m) (n:=10*m) (d:=9) (H:=220)
    (by decide) (by decide) ((by decide : 2^127 ≤ 2^128).trans h₂) (by omega) ha
  have g : Grid t 9 := ⟨h₂.trans hx.le,hp,hs⟩
  have h₁ := fourth36 hl (g.short (by decide)) hr (by omega)
  have h₃ := ample_six (m:=4*t) (n:=9*t) hl (by omega) (by omega) (by omega)
  rw [mult_eq 4 t,mult_eq 9 t,←mul_assoc] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right h₃
  have h₅ := g.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at h₅
  have h₆ := Nat.mul_le_mul_right (a t) (show 220≤ mult 9 t by omega)
  rw [←mult_eq] at h₆
  have := increasing hx
  have := increasing ht
  omega

end A211384Dual18
#print axioms A211384Dual18.first_twenty_seven_impossible
#print axioms A211384Dual18.first_ten
