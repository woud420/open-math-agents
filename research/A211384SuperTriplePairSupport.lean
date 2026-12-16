import A211384SuperTriplePairDeletions

/-!
# Consequences for the prime factors of the recovered quotients
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem Rich.no_single (h : Rich N 1) (hn : 3≤N) (hp : p.Prime) (hd : p∣N)
    : ∀ k, Nat.Prime k → k∣row N p → ∃ s, Nat.Prime s ∧ s∣N ∧ s≠p ∧
      ¬k∣row N s ∧ 1 < (row N p).gcd (row N s) := by
  intro k hk hk'
  have he : ∃ s, Nat.Prime s ∧ s∣N ∧ ¬k∣row N s := by
    by_contra! he
    exact hk.ne_one (all_divide hn he)
  obtain ⟨s,hs,hs',ht'⟩ := he
  have hx : p≠s := by rintro rfl;contradiction
  exact ⟨s,hs,hs',Ne.symm hx,ht',h p s hp hd hs hs' hx⟩

theorem Rich.no_power (h : Rich N 1) (hn : 3≤N) (hp : p.Prime) (hd : p∣N) :
    ¬ IsPrimePow (row N p) := by
  intro hh
  obtain ⟨k,⟨hk,hk'⟩,hu⟩ := isPrimePow_iff_unique_prime_dvd.mp hh
  obtain ⟨s,hs,hs',_,hno,hl⟩ := h.no_single hn hp hd k hk hk'
  obtain ⟨t,ht,ht'⟩ := Nat.exists_prime_and_dvd hl.ne'
  have h₀ := hu t ⟨ht,ht'.trans (Nat.gcd_dvd_left ..)⟩
  subst t
  exact hno (ht'.trans (Nat.gcd_dvd_right ..))

theorem Rich.third (h : Rich N 1) (hn : 3≤N) (hp : p.Prime) (hd : p∣N)
    (hq : q.Prime) (ht : q∣N) (hne : p≠q) :
    ∃ s, Nat.Prime s ∧ s∣N ∧ s≠p ∧ s≠q := by
  obtain ⟨k,hk,hk'⟩ := Nat.exists_prime_and_dvd (h p q hp hd hq ht hne).ne'
  obtain ⟨s,hs,hs',hsp,hu,_⟩ := h.no_single hn hp hd k hk (hk'.trans (Nat.gcd_dvd_left ..))
  exact ⟨s,hs,hs',hsp,by rintro rfl;exact hu (hk'.trans (Nat.gcd_dvd_right ..))⟩

theorem two_only (hb : 0<B) :
    ∀ᶠ n : ℕ in atTop, ∀ p q d, n=p*q*d → Nat.Prime p → Nat.Prime q → p≠q →
      1<d → (∀ t, Nat.Prime t → t∣n → t=p ∨ t=q) →
        Q 2 n=2 → 2<Q 2 (n-1) → Failure (2*n) B := by
  filter_upwards [large_deletions hb 1,eventually_ge_atTop 3] with n h hn p q d hh hp hq hne hd hs hv hw
  by_contra he
  have ht := h hv hw he p q d hh hp hq hd hne
  have hl : 0<common p q d := by
    have h₁ := apos (Nat.mul_pos hp.pos (show 0<d by omega))
    rw [←mul_Q] at h₁
    exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mul_pos_right h₁)
  have h₀ : (row n p).gcd (row n q)=1 := by
    apply all_divide hn
    intro t ht hd
    rcases hs t ht hd with rfl|rfl
    · exact Nat.gcd_dvd_left ..
    exact Nat.gcd_dvd_right ..
  omega

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.Rich.no_power
#print axioms SuperGrowth.Triple.PairWindow.Rich.third
#print axioms SuperGrowth.Triple.PairWindow.two_only
