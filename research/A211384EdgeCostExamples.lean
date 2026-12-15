import A211384EdgeJumpProduct

/-!
# Explicit common divisors at two and three times a prime

The examples at the largest moduli permit tests for quotients up to
90720 and 65520 respectively.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000

variable {k t m n b d e : ℕ}

def Common (k t b : ℕ) := b∣a (k*(t-1)) ∧ b∣a (k*t-1)

theorem common_of_divisors (hd : d∣k*(t-1)) (he : e∣k*t-1)
    (h₁ : b∣a d) (h₂ : b∣a e) : Common k t b :=
  ⟨h₁.trans (term_dvd hd),h₂.trans (term_dvd he)⟩

theorem common_2_120 (hr : t%432=257) : Common 2 t 120 :=
  common_of_divisors (d:=32) (e:=27) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_2_240 (hr : t%864=257) : Common 2 t 240 :=
  common_of_divisors (d:=64) (e:=27) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_2_360 (hr : t%1008=977) : Common 2 t 360 :=
  common_of_divisors (d:=32) (e:=63) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_2_560 (hr : t%1440=833) : Common 2 t 560 :=
  common_of_divisors (d:=64) (e:=45) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_2_2520 (hr : t%3168=545) : Common 2 t 2520 :=
  common_of_divisors (d:=64) (e:=99) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_2_5040 (hr : t%4320=3713) : Common 2 t 5040 :=
  common_of_divisors (d:=64) (e:=135) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_2_90720 (hr : t%20160=18113) : Common 2 t 90720 :=
  common_of_divisors (d:=128) (e:=315) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_3_120 (hr : t%96=43) : Common 3 t 120 :=
  common_of_divisors (d:=18) (e:=32) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_3_336 (hr : t%320=171) : Common 3 t 336 :=
  common_of_divisors (d:=30) (e:=64) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_3_1680 (hr : t%960=811) : Common 3 t 1680 :=
  common_of_divisors (d:=90) (e:=64) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_3_65520 (hr : t%4620=2707) : Common 3 t 65520 :=
  common_of_divisors (d:=198) (e:=140) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem common_bound (hk : 2≤k) (hm : 2≤ m) (hi : k*m≤n)
    (P : Finset ℕ) (hP : ∀ t∈P, t.Prime ∧ m<t ∧ k*t≤n ∧
      ∃ c, b≤c ∧ Common k t c) :
    b*a m < a n ∨ a (k*m)+(∑ t∈P,(a t+1)) ≤ a n := by
  rcases lt_or_ge (b*a m) (a n) with h|h
  · exact .inl h
  right
  apply arb_sum hk hm hi P
  intro t ht
  obtain ⟨hp,hl,hu,c,hc,h₁,h₂⟩ := hP t ht
  refine ⟨hp,hl,hu,c,h₁,h₂,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (pos t hp.pos)
  rw [←mult_eq]
  exact ((increasing.monotone hu).trans h).trans
    (Nat.mul_le_mul hc (increasing.monotone hl.le))

#print axioms common_2_90720
#print axioms common_3_65520
#print axioms common_bound
end A211384Edge
