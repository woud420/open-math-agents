import A211384SuperTriplePairRemainder

/-!
# Necessary conditions on every recovered quotient at once
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

/-- The prime t and the exponent i may vary with n. -/
theorem simultaneous (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      (∀ p q, Nat.Prime p → Nat.Prime q → n≠p*q) ∧
      (∀ p q d, n=p*q*d → Nat.Prime p → Nat.Prime q → p≠q →
        C*common p q d < (row n p).gcd (row n q) ∧ C*Q p d < Q p (q*d)) ∧
      (∀ p q, Nat.Prime p → p∣n → Nat.Prime q → q∣n → p≠q →
        ∃ s, Nat.Prime s ∧ s∣n ∧ s≠p ∧ s≠q) ∧
      (∀ p, Nat.Prime p → p∣n → ¬IsPrimePow (row n p) ∧
        ∀ t i b, Nat.Prime t → t∣row n p → 0<b → row n p ∣ t^i*b → C<b) := by
  filter_upwards [no_semi hb,large_deletions hb C,row_bound hb C,rich hb 1,
    far_from_powers hb C,eventually_ge_atTop 3] with n hs hl hr hh hf hn hv hw he
  have hs' := hs hv hw he
  have hh' := hh hv hw he hs'
  refine ⟨hs',?_,fun p q hp hd hq ht hne => hh'.third hn hp hd hq ht hne,
    fun p hp hd => ⟨hh'.no_power hn hp hd,fun t i b => hf hv hw he p t i b hp hd⟩⟩
  intro p q d h hp hq hne
  have hd : 1<d := by
    have := Nat.pos_of_mul_pos_left (show 0<p*q*d by omega)
    by_contra! h₀
    rw [show d=1 by omega,mul_one] at h
    exact hs' p q hp hq h
  exact ⟨hl hv hw he p q d h hp hq hd hne,hr p q d h hp hq hd hne hv he⟩

theorem separated (hn : 3≤N) (h : ∀ s, Nat.Prime s → s∣N → s=p ∨ s=q ∨ s=r) :
    ((row N p).gcd (row N q)).Coprime ((row N p).gcd (row N r)) := by
  apply all_divide hn
  intro s hs ht
  rcases h s hs ht with rfl|rfl|rfl
  · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)

theorem triple (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∀ p q r, n=p*q*r → Nat.Prime p → Nat.Prime q → Nat.Prime r → p≠q → p≠r →
        ∃ u v : ℕ, C*common p q r < u ∧ C*common p r q < v ∧
          u.Coprime v ∧ u*v∣row n p ∧ u∣row n q ∧ v∣row n r := by
  filter_upwards [simultaneous hb C,eventually_ge_atTop 3] with n h hn hv hw he p q r hh hp hq hr h₁ h₂
  have h₀ := (h hv hw he).2.1
  have hc := separated (p:=p) (q:=q) (r:=r) hn (by
    intro s hs ht
    rw [hh] at ht
    rcases hs.dvd_mul.mp ht with h|h
    · rcases hs.dvd_mul.mp h with h|h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hs hp).mp h)
      exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp h))
    exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hs hr).mp h)))
  exact ⟨_,_,(h₀ p q r hh hp hq h₁).1,(h₀ p r q (hh.trans (mul_right_comm ..)) hp hr h₂).1,
    hc,hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..),
    Nat.gcd_dvd_right ..,Nat.gcd_dvd_right ..⟩

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.simultaneous
#print axioms SuperGrowth.Triple.PairWindow.separated
#print axioms SuperGrowth.Triple.PairWindow.triple
