import A211384SuperTriplePlateauRegion
import A211384SuperTriplePairRows

/-!
# Every sufficiently large drop forces large recovered quotients

There are no assumptions about earlier decreases. The largest prime
of any triple qualifies. If the triple is balanced, all primes qualify.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

open PairWindow

theorem cutoff (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → p ∣ n → 2*n ≤ 7*p^3 →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      n^k < row n p ∧ a (2*n) < (4*row n p)^5 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (5*(k+2)))
  filter_upwards [region,eventually_ge_atTop N,eventually_ge_atTop 3] with n hn hm h
  intro p hp hd hs hv hw
  have ht : 2*(n/p)^3 ≤ 7*n^2 := by
    have h₀ := Nat.mul_le_mul_right ((n/p)^3) hs
    rw [mul_assoc 7, ←mul_pow, Nat.mul_div_cancel' hd] at h₀
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
    convert h₀ using 1 <;> ring
  have hk := hn (n/p) ht
  have hr : a (2*n) < (4*row n p)^5 := by
    have hl := Nat.pow_le_pow_left (two_m h hv hw) 5
    rw [←(PairWindow.split h hp hd).1,←mul_assoc, mul_pow] at hl
    have hg := Nat.mul_lt_mul_of_pos_left hk (pow_pos (by
      have ha := apos (show 0 < 2*n by omega)
      have := two_m h hv hw
      rw [←(PairWindow.split h hp hd).1, ←mul_assoc] at this
      exact Nat.pos_of_mul_pos_right (ha.trans_le this)) 5)
    rw [pow_succ' (a (2*n)) 4] at hl
    exact Nat.lt_of_mul_lt_mul_right (hl.trans_lt hg)
  refine ⟨?_,hr⟩
  have hbig := ((hN (2*n) (by omega)).trans hr)
  rw [mul_comm 5, pow_mul] at hbig
  have hlow : 4*n^k ≤ (2*n)^(k+2) := by
    rw [pow_add,mul_comm _ ((2*n)^2)]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
  exact Nat.lt_of_mul_lt_mul_left (hlow.trans_lt (lt_of_not_ge fun he =>
    hbig.not_ge (Nat.pow_le_pow_left he _)))

theorem largest (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q r : ℕ, p ≤ q → q ≤ r → r.Prime → n=p*q*r →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      n^k < row n r ∧ a (2*n) < (4*row n r)^5 := by
  filter_upwards [cutoff k] with n hn
  rintro p q r hp hq hr rfl hv hw
  refine hn r hr (dvd_mul_left ..) ?_ hv hw
  have h : p*q*r ≤ r*r*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hp.trans hq) hq)
  rw [pow_succ, sq]
  omega

theorem balanced (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q r : ℕ, p ≤ q → q ≤ r → 2*(q*r) ≤ 7*p^2 → n=p*q*r →
      Q 2 n = 2 → 2 < Q 2 (n-1) → ∀ t : ℕ, t.Prime → t ∣ n →
      (p ≤ t → n^k < row n t ∧ a (2*n) < (4*row n t)^5) := by
  filter_upwards [cutoff k] with n hn
  rintro p q r _ _ hs rfl hv hw t ht hd hl
  refine hn t ht hd ?_ hv hw
  rw [mul_assoc p q, mul_left_comm 2]
  exact (Nat.mul_le_mul_left p hs).trans (by
    rw [mul_left_comm p 7, ←pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.cutoff
#print axioms SuperGrowth.Triple.Plateau.largest
#print axioms SuperGrowth.Triple.Plateau.balanced
