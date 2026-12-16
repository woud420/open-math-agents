import A211384SuperTriplePairSize
import A211384SuperTripleDenominator

/-!
# Finding a large common factor avoiding two prescribed primes
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem avoid_one (hn : 3≤N) (ht : t.Prime) :
    ∃ p, Nat.Prime p ∧ p∣N ∧ ¬t∣row N p := by
  by_contra! h
  exact ht.ne_one (all_divide hn h)

theorem avoid_two (hn : 3≤N) (h : Rich N C)
    (hl : ∀ p, Nat.Prime p → p∣N → 1<row N p) (hx : x.Prime) (hy : y.Prime) :
    ∃ p q, Nat.Prime p ∧ p∣N ∧ Nat.Prime q ∧ q∣N ∧ p≠q ∧
      C < (row N p).gcd (row N q) ∧ ¬x∣(row N p).gcd (row N q) ∧
      ¬y∣(row N p).gcd (row N q) := by
  obtain ⟨p,hp,hd,hs⟩ := avoid_one hn hx
  obtain ⟨q,hq,ht,hu⟩ := avoid_one hn hy
  by_cases h₀ : p=q
  · subst q
    obtain ⟨q,hq,ht,hne⟩ := another hn hl hp hd
    exact ⟨p,q,hp,hd,hq,ht,hne,h p q hp hd hq ht hne,
      fun he => hs (he.trans (Nat.gcd_dvd_left ..)),fun he => hu (he.trans (Nat.gcd_dvd_left ..))⟩
  exact ⟨p,q,hp,hd,hq,ht,h₀,h p q hp hd hq ht h₀,
    fun he => hs (he.trans (Nat.gcd_dvd_left ..)),fun he => hu (he.trans (Nat.gcd_dvd_right ..))⟩

theorem away (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∀ x y, Nat.Prime x → Nat.Prime y →
        ∃ g, C<g ∧ g∣M n ∧ ¬x∣g ∧ ¬y∣g ∧
          ∃ p q, Nat.Prime p ∧ p∣n ∧ Nat.Prime q ∧ q∣n ∧ p≠q ∧
            g=(row n p).gcd (row n q) := by
  filter_upwards [all_large 1,rich hb C,no_semi hb,eventually_ge_atTop 3] with n h hs hm hn hv hw he x y hx hy
  obtain ⟨p,q,hp,hd,hq,ht,hne,hg,h₁,h₂⟩ :=
    avoid_two hn (hs hv hw he (hm hv hw he)) (h hv hw) hx hy
  exact ⟨_,hg,(Nat.gcd_dvd_left ..).trans ((dvd_mul_right ..).trans
    (dvd_of_eq (split hn hp hd).1)),h₁,h₂,p,q,hp,hd,hq,ht,hne,rfl⟩

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.avoid_two
#print axioms SuperGrowth.Triple.PairWindow.away
