import A211384Edge18Ten
import A211384Low18Sixth

/-!
# Descent at the first low quotient at twenty-five or twenty-seven times a prime
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem first_multiplier (hl : FirstLow d) :
    ∃ R : ℕ, 1≤R ∧ R≤3 ∧ a d=R*M d := by
  have hd := hl.large
  obtain ⟨R,hR⟩ := modulus_dvd (show 3≤d by omega)
  rw [mul_comm] at hR
  have hx := (three_jump hl.1 hl.2.1 hl.prev).2.1
  rw [hR] at hx
  have hh := Nat.le_of_mul_le_mul_right hx (modulus_pos (by omega))
  have := pos d (by omega)
  exact ⟨R,by by_contra! h;rw [show R=0 by omega,zero_mul] at hR;omega,hh,hR⟩

theorem odd_three (hl : FirstLow d) (hp : q.Prime) (he : ¬Earlier (2*d))
    (hh : d=25*q ∨ d=27*q) : mult 2 d=3 := by
  have hv := hl.2.1
  have hx := hl.prev
  have hd := hl.large
  have := mult_lower (show 0<d by omega) 2
  by_contra! h
  have h₂ : mult 2 d=2 := by omega
  rcases hh with rfl|rfl
  · apply he
    rw [show 2*(25*q)=50*q by omega]
    exact five_descent hp h₂ (by omega)
  have := (nine_fall hp (.inr rfl) h₂).1
  omega

variable (h : A211384Six18.window 0 15000)
include h

theorem twenty_seven (hl : FirstLow (27*q)) (hq : q.Prime) : Earlier (54*q) := by
  by_contra he
  have hd := hl.large
  have hv := odd_three hl hq (by rwa [show 2*(27*q)=54*q by omega]) (.inr rfl)
  have hm := A211384Low18.first_triple_modulus h (m:=9*q)
    (by rwa [show 3*(9*q)=27*q by omega]) (by rwa [show 6*(9*q)=54*q by omega])
  obtain ⟨R,hR,hR',ha⟩ := first_multiplier hl
  have hc : Cut 3 2 (3^2*q) R 3 3 := by
    apply Cut.at_power (t:=1) Nat.prime_three hq
    interval_cases R <;> decide +kernel
  have h₁ := hc.bound Nat.prime_three (by omega) (by omega) (by decide) (by decide)
    (by rwa [show 3*(3^2*q)=27*q by omega]) (by rwa [show 3*(3^2*q)=27*q by omega])
  rw [show 3^2*q=9*q by omega] at h₁
  have := Nat.le_of_dvd (by have := pos (9*q) (by omega);omega : 0<a (9*q)*3) h₁
  omega

theorem twenty_five (hl : FirstLow (25*q)) (hq : q.Prime) : Earlier (50*q) := by
  by_contra he
  have hd := hl.large
  have hv := odd_three hl hq (by rwa [show 2*(25*q)=50*q by omega]) (.inl rfl)
  have hx := ten_220 h (m:=5*q) (by omega) (by omega) he
  obtain ⟨R,hR,hR',ha⟩ := first_multiplier hl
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
  rw [show 10*(5*q)=50*q by omega] at hx
  have h₃ := Nat.lt_of_mul_lt_mul_right (show 73*a (5*q)< mult 5 (5*q)*a (5*q) by omega)
  have h₄ : mult 5 (5*q)=93 := by
    obtain ⟨b,hb⟩ := h₀
    by_cases hh : b≤1
    · interval_cases b <;> omega
    have := Nat.mul_le_mul_left (mult 5 (5*q)) (show 2≤b by omega)
    omega
  rw [h₄] at h₂
  have h₅ : a (50*q)=279*a (5*q) := by omega
  have h₆ := Mid.fifth (m:=10*q) (n:=50*q) (by omega) (by omega) le_rfl he
  have h₇ := mult_eq 2 (5*q)
  rw [show 2*(5*q)=10*q by omega] at h₇
  have h₈ := Nat.lt_of_mul_lt_mul_right
    (show mult 2 (5*q)*a (5*q)<8*a (5*q) by omega)
  have h₉ := before_low hl (n:=5*q) (by omega) (by omega)
  have ha' := term_dvd (show 10*q∣50*q from ⟨5,by omega⟩)
  rw [h₇,h₅] at ha'
  have hh := Nat.dvd_of_mul_dvd_mul_right (pos _ (show 0<5*q by omega)) ha'
  interval_cases mult 2 (5*q) <;> omega

end A211384Edge18
#print axioms A211384Edge18.first_multiplier
#print axioms A211384Edge18.odd_three
#print axioms A211384Edge18.twenty_seven
#print axioms A211384Edge18.twenty_five
