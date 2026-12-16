import A211384EdgeUnaligned
import A211384UniversalOddEven
import A211384UniversalEvenOdd

/-!
# A high prime power in a pair of 262-smooth indices
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth A211384Edge

def stubborn (e o : ℕ) : Prop :=
  (2^128 ≤ e ∧ ∃ p∈EvenOdd.repeated, p^12∣e) ∨
  o = 193^4 ∨ o = 197^3 ∨ (2^100 ≤ o ∧ ∃ p∈OddEven.repeated, p^5∣o)

theorem opposite262 {e o : ℕ} (he : 2∣e) (hl : 5000000≤e) (hl' : 5000000≤o)
    (hc : (a e).Coprime (a o)) (hi : e+1=o ∨ o+1=e)
    (hs : Smooth 262 e) (ho : Smooth 262 o) : stubborn e o := by
  by_cases h : 2∣a e
  · right
    have ha : (a o).Coprime 6 := by
      rw [show 6=2*3 by decide]
      exact (hc.symm.of_dvd_right h).mul_right (hc.symm.of_dvd_right (even_three he))
    exact OddEven.large_odd hl' ha hc.symm hi.symm ho hs
  left
  have ha := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
  exact EvenOdd.large_even he hl ha hc hi
    (fun p hp hd => (hs p hp hd).trans (by decide))
    (fun p hp hd => (ho p hp hd).trans (by decide))

theorem large_pair262 {n : ℕ} (hu : Bad n) (hs : Smooth 262 n) (ht : Smooth 262 (n-1)) :
    if 2∣n then stubborn n (n-1) else stubborn (n-1) n := by
  have hl : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have hc : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  split
  next h => exact opposite262 h (by omega) (by omega) hc (by omega) hs ht
  next h => exact opposite262 (by omega) (by omega) (by omega) hc.symm (by omega) ht hs

set_option maxRecDepth 48000
set_option maxHeartbeats 1000000

theorem jump262 {n : ℕ} (hu : Bad n) (he : 2∣n) (h₆ : 6∣a n)
    (hj : 5*a (n-2) < 4*a (n-1)) (hs : Smooth 262 n) (ht : Smooth 262 (n-1)) :
    2^100 ≤ n-1 ∧ ∃ p∈OddEven.repeated, p^5∣n-1 := by
  have hl : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have hc : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  have ha := hc.symm.of_dvd_right h₆
  have h := OddEven.large_odd (by omega) ha hc.symm (by omega) ht hs
  rcases h with h|h|h
  · exact (no_previous_power (by omega) hu.2.2.2.2 h₆ hj (by omega)
      (by decide +kernel : Nat.Prime 193) 4 h).elim
  · exact (no_previous_power (by omega) hu.2.2.2.2 h₆ hj (by omega)
      (by decide +kernel : Nat.Prime 197) 3 h).elim
  exact h

theorem double262 {d : ℕ} (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hj : 5*(mult 2 (d-1)*a (d-1))+4 < 8*a d)
    (hs : Smooth 262 d) (ht : Smooth 262 (2*d-1)) :
    2^100 ≤ 2*d-1 ∧ ∃ p∈OddEven.repeated, p^5∣2*d-1 := by
  have h₀ : Smooth 262 (2*d) := by
    intro p hp hd
    rcases hp.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h];decide
    exact hs p hp h
  have h₁ := even_three (dvd_mul_right 2 d)
  have h₂ : 6∣a (2*d) := by rw [mult_eq 2 d,hv] at h₁ ⊢; omega
  apply jump262 hu (by omega) h₂ _ h₀ ht
  have h := hu.2.2.2.2
  rw [mult_eq 2 d,hv] at h
  rw [show 2*d-2=2*(d-1) by omega,mult_eq 2 (d-1)]
  omega

end A211384Universal
#print axioms A211384Universal.double262
#print axioms A211384Universal.jump262
#print axioms A211384Universal.large_pair262
