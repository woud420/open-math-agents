import A211384TriCost
import A211384DilationSixthGlobal

/-!
# No fall to two at nine or twenty-seven times a prime
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

open A211384Global A211384Edge A211384Prong

variable {m q n b : ℕ}

theorem six_ratio (hd : 7 ≤ 3*m) (hv : mult 2 (3*m)=2) :
    11 ≤ mult 3 m := by
  have h₀ := low_double hd hv
  have h₁ := six_global (by omega : 200 ≤ m)
  rw [show 6*m=2*(3*m) by omega,mult_eq 2 (3*m),hv,mult_eq 3 m,←mul_assoc] at h₁
  have := Nat.lt_of_mul_lt_mul_right h₁
  omega

theorem Cut.third (hc : Cut 3 2 m 2 2 b) (hd : 8 ≤ 3*m)
    (hv : mult 2 (3*m)=2) (hb : 0 < b)
    (ha : a (3*m)=M (3*m) ∨ a (3*m)=2*M (3*m)) :
    11 ≤ 2*b := by
  have hl := six_ratio (by omega) hv
  rcases ha with ha|ha
  · have ht := (hc.weaken (by decide) (by decide) (by decide : 2*1 ∣ 2*2)).dvd
      (by decide) (by omega) (by omega) (by decide) hb (by simpa using ha) hv
    have := Nat.le_of_dvd (by omega : 0 < 1*b) ht
    omega
  have ht := hc.dvd (by decide) (by omega) (by omega) (by decide) hb ha hv
  exact hl.trans (Nat.le_of_dvd (by omega) ht)

theorem nine_full (hq : q.Prime) (hn : n=9*q ∨ n=27*q)
    (hv : mult 2 n=2) (ha : a n=M n ∨ a n=2*M n) : False := by
  have := hq.two_le
  rcases hn with hn|hn
  · have hc : Cut 3 2 (3^1*q) 2 2 5 := Cut.at_power (t:=0) (by decide) hq (by decide +kernel)
    rw [show n=3*(3^1*q) by omega] at hv ha
    exact (by decide : ¬11 ≤ 2*5) (hc.third (by omega) hv (by decide) ha)
  have hc : Cut 3 2 (3^2*q) 2 2 3 := Cut.at_power (t:=2) (by decide) hq (by decide +kernel)
  rw [show n=3*(3^2*q) by omega] at hv ha
  exact (by decide : ¬11 ≤ 2*3) (hc.third (by omega) hv (by decide) ha)

theorem nine_fall (hq : q.Prime) (hn : n=9*q ∨ n=27*q) (hv : mult 2 n=2) :
    mult 2 (n-1)=2 ∧ 2*M n < a n ∧ 2*a n ≤ 3*a (n-1) := by
  have := hq.two_le
  have hd : 8 ≤ n := by omega
  have hl := mult_lower (by omega : 0 < n-1) 2
  have hh := nine_full hq hn hv
  have h₁ : mult 2 (n-1)=2 := by
    by_contra! h
    exact hh (drop_two hd hv (by omega)).2.1
  have h₂ : 2*a n ≤ 3*a (n-1) := le_of_not_gt fun h =>
    hh (low_multiplier (by omega) h)
  obtain ⟨r,hr⟩ := modulus_dvd (by omega : 3 ≤ n)
  have h₀ := pos _ (by omega : 0 < n)
  have h₃ : 2 < r := by
    by_contra! h
    interval_cases r <;> apply hh <;> omega
  exact ⟨h₁,by rw [hr,mul_comm 2];exact Nat.mul_lt_mul_of_pos_left h₃ (modulus_pos (by omega)),h₂⟩

end A211384Greedy
#print axioms A211384Greedy.six_ratio
#print axioms A211384Greedy.Cut.third
#print axioms A211384Greedy.nine_full
#print axioms A211384Greedy.nine_fall
