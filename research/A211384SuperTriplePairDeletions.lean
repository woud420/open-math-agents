import A211384SuperTriplePairRows

/-!
# Pairwise growth in every pair of prime deletions
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem ratio (hp : p.Prime) (hq : q.Prime) (hd : 0<d) :
    top p q d=height (p*q*d)*(row (p*q*d) p).gcd (row (p*q*d) q) := by
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hd
  have h₁ : p * q * d / p = q*d := by rw [mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have h₂ : p * q * d / q = p*d := by rw [mul_comm p q,mul_assoc,Nat.mul_div_cancel_left _ hq.pos]
  have hv := (split (by omega : 3≤p*q*d) hp (dvd_mul_of_dvd_left (dvd_mul_right ..) d)).2
  have hw := (split (by omega : 3≤p*q*d) hq (dvd_mul_of_dvd_left (dvd_mul_left ..) d)).2
  rw [h₁] at hv
  rw [h₂] at hw
  rw [top,hv,hw,Nat.gcd_mul_left]

theorem large_deletions (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∀ p q d, n=p*q*d → Nat.Prime p → Nat.Prime q → 1<d → p≠q →
        C*common p q d < (row n p).gcd (row n q) := by
  filter_upwards [all_pairs hb (2*C),eventually_ge_atTop 3] with n h hn hv hw he p q d hh hp hq hd hne
  have ht := h p q d hh hp hq hd hne hv he
  have hh' := small_height hn hv hw
  rw [ratio hp hq (by omega),←hh,mul_assoc 2] at ht
  have := Nat.mul_le_mul_right ((row n p).gcd (row n q)) hh'
  omega

def Rich (n C : ℕ) : Prop :=
  ∀ p q, Nat.Prime p → p∣n → Nat.Prime q → q∣n → p≠q → C < (row n p).gcd (row n q)

theorem rich (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      (∀ p q, Nat.Prime p → Nat.Prime q → n≠p*q) → Rich n C := by
  filter_upwards [large_deletions hb C,eventually_ge_atTop 1] with n h hn hv hw he hs p q hp hd hq ht hne
  obtain ⟨d,hh⟩ := (hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).mul_dvd_of_dvd_of_dvd hd ht
  have hd' : 1<d := by
    have := Nat.pos_of_mul_pos_left (show 0<p*q*d by omega)
    have hh' := hs p q hp hq
    by_contra! h
    rw [show d=1 by omega,mul_one] at hh
    contradiction
  have h₁ := apos (Nat.mul_pos hp.pos (show 0<d by omega))
  rw [←mul_Q] at h₁
  have h₂ : 0<common p q d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mul_pos_right h₁)
  exact (Nat.le_mul_of_pos_right C h₂).trans_lt (h hv hw he p q d hh hp hq hd' hne)

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.ratio
#print axioms SuperGrowth.Triple.PairWindow.large_deletions
#print axioms SuperGrowth.Triple.PairWindow.rich
