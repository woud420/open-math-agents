import A211384SuperTriplePlateauGrid
import A211384SuperTriplePlateauRows

/-!
# A lower bound for every recovered quotient at a prime of polynomial size
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

open PairWindow
variable {D : ℕ}

theorem row_width (hn : 3 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (hv : Q 2 n = 2) (hw : 2 < Q 2 (n-1))
    (hl : a (n/p)^(E+1) < a (2*n)^E) :
    a (2*n) < (4*row n p)^(E+1) := by
  have hu := two_m hn hv hw
  rw [←(PairWindow.split hn hp hd).1,←mul_assoc] at hu
  have ht := Nat.pos_of_mul_pos_right ((apos (show 0 < 2*n by omega)).trans_le hu)
  have hs := Nat.pow_le_pow_left hu (E+1)
  rw [mul_pow, pow_succ' (a (2*n)) E] at hs
  exact Nat.lt_of_mul_lt_mul_right
    (hs.trans_lt (Nat.mul_lt_mul_of_pos_left hl (pow_pos ht _)))

theorem large (hp : Pullback) (hd : DenseIndices) (D : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ p : ℕ, p.Prime → p ∣ n → n ≤ p^(D+1) →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      n^k < row n p ∧ a (2*n) < (4*row n p)^(E+1) := by
  obtain ⟨E,he,hs⟩ := scales hp hd D
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨E,he,fun k => ?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (superpolynomial ((k+2)*(E+1)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop J,eventually_ge_atTop 3]
    with n hn hj hg
  intro p ht hv hw h₁ h₂
  have hl : (n/p)^(D+1) ≤ (2*n)^D := by
    apply le_trans _ (Nat.pow_le_pow_left (by omega : n ≤ 2*n) _)
    have h₀ := Nat.mul_le_mul_right ((n/p)^(D+1)) hw
    rw [←mul_pow, Nat.mul_div_cancel' hv, pow_succ' n D] at h₀
    exact Nat.le_of_mul_le_mul_left h₀ (by omega : 0 < n)
  have hr := row_width hg ht hv h₁ h₂ (hN (2*n) (by omega) _ hl)
  refine ⟨?_,hr⟩
  have hbig := ((hJ (2*n) (by omega)).trans hr)
  rw [pow_mul] at hbig
  have hlow : 4*n^k ≤ (2*n)^(k+2) := by
    rw [pow_add,mul_comm _ ((2*n)^2)]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
  exact Nat.lt_of_mul_lt_mul_left (hlow.trans_lt (lt_of_not_ge fun he =>
    hbig.not_ge (Nat.pow_le_pow_left he _)))

theorem triple_rows (hp : Pullback) (hd : DenseIndices) (D : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ p q r : ℕ, p ≤ q → q ≤ r → p.Prime → q.Prime → r.Prime →
      n = p*q*r → n ≤ p^(D+1) → Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ t : ℕ, t.Prime → t ∣ n →
      n^k < row n t ∧ a (2*n) < (4*row n t)^(E+1) := by
  obtain ⟨E,he,hs⟩ := large hp hd D
  refine ⟨E,he,fun k => ?_⟩
  filter_upwards [hs k] with n hn
  rintro p q r h₁ h₂ h₃ h₄ h₅ rfl hw hu hv t ht hd
  have hl : p ≤ t := by
    rcases ht.dvd_mul.mp hd with h|h
    · rcases ht.dvd_mul.mp h with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq ht h₃).mp h).symm.le
      exact h₁.trans ((Nat.prime_dvd_prime_iff_eq ht h₄).mp h).symm.le
    exact (h₁.trans h₂).trans ((Nat.prime_dvd_prime_iff_eq ht h₅).mp h).symm.le
  exact hn t ht hd (hw.trans (Nat.pow_le_pow_left hl _)) hu hv

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.large
#print axioms SuperGrowth.Triple.Plateau.triple_rows
