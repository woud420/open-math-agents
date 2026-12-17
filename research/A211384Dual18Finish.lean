import A211384Dual18Odd

/-!
# First low indices exclude twenty-five times a prime

Only the first low assumption is needed. The bounded interval
is covered by the finite estimate.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem first_twenty_five_impossible (hl : FirstLow (25*q)) (hq : q.Prime) : False := by
  have hd := hl.large
  have hx := first_ten hl (m:=5*q) (by omega) (by omega)
  rw [show 10*(5*q)=50*q by omega] at hx
  have hv : mult 2 (25*q)=3 := by
    have hm := mult_lower (by omega : 0<25*q) 2
    have h := hl.2.1
    by_contra! hh
    have hw := hl.prev
    have h₂ : mult 2 (25*q)=2 := by omega
    have hf := (five_double_reset hq h₂ (by omega)).1
    have ht := mult_eq 2 (25*q)
    rw [h₂,show 2*(25*q)=50*q by omega] at ht
    omega
  obtain ⟨R,hR,hR',ha⟩ := A211384Edge18.first_multiplier hl
  have hc : Cut 5 2 (5^1*q) R 3 31 := by
    apply Cut.at_power (t:=0) (by decide) hq
    rw [pow_zero,mul_one]
    decide +kernel
  have h₀ := hc.dvd (by decide) (by omega) (by omega) (by decide) (by decide)
    (by rwa [show 5*(5^1*q)=25*q by omega]) (by rwa [show 5*(5^1*q)=25*q by omega])
  rw [pow_one] at h₀
  have h₁ := mult_eq 2 (25*q)
  rw [hv,show 2*(25*q)=50*q by omega] at h₁
  have h₂ := mult_eq 5 (5*q)
  rw [show 5*(5*q)=25*q by omega] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right (show 73*a (5*q)< mult 5 (5*q)*a (5*q) by omega)
  have h₄ : mult 5 (5*q)=93 := by
    obtain ⟨b,hb⟩ := h₀
    by_cases hh : b≤1
    · interval_cases b <;> omega
    have := Nat.mul_le_mul_left (mult 5 (5*q)) (show 2≤b by omega)
    omega
  rw [h₄] at h₂
  have h₅ : a (50*q)=279*a (5*q) := by omega
  have h₆ : 36*a (10*q)<a (50*q) := by
    rw [show 50*q=5*(10*q) by omega]
    rcases le_total (10*q) (2^127) with hh|hh
    · have := A211384Universal.Budget.effective (m:=10*q) (z:=5*(10*q))
        (by omega) (hh.trans (by decide)) (by omega)
      omega
    exact first_five hl hh (by omega)
  have h₇ := mult_eq 2 (5*q)
  rw [show 2*(5*q)=10*q by omega] at h₇
  have h₈ := Nat.lt_of_mul_lt_mul_right
    (show mult 2 (5*q)*a (5*q)<8*a (5*q) by omega)
  have h₉ := before_low hl (n:=5*q) (by omega) (by omega)
  have ha' := term_dvd (show 10*q∣50*q from ⟨5,by omega⟩)
  rw [h₇,h₅] at ha'
  have hh := Nat.dvd_of_mul_dvd_mul_right (pos _ (show 0<5*q by omega)) ha'
  interval_cases mult 2 (5*q) <;> omega

end A211384Dual18
#print axioms A211384Dual18.first_twenty_five_impossible
