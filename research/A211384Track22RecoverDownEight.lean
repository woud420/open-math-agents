import A211384Track22RecoverDownCount

/-!
# Eight decreases or an earlier jump on at least three distinct prime factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.down_eight (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838 ≤ z) (hu : 4*z ≤ 3*q) :
    8 ≤ (downSet 2 z q).card ∨
    ∃ i ∈ downSet 2 z q, 2*Q 2 i < Q 2 (i-1) ∧ 2*a (i-1) < a i ∧
      a i = modulus i ∧ 3 ≤ i.primeFactors.card := by
  have hn := h.binary.1
  have hh := (h.tri_paid hp hz hu).1.trans_le h.binary.2
  by_cases h₁ : 8 ≤ (downSet 2 z q).card
  · exact .inl h₁
  right
  by_contra! he
  have hb (i : ℕ) (hi : i ∈ downSet 2 z q) : 1*Q 2 (i-1) ≤ 2*Q 2 i := by
    obtain ⟨hl,ht,_⟩ := downSet_mem.mp hi
    by_contra! hx
    have hg : 2*a (i-1) < a i := by
      by_contra! h'
      exact hx.not_ge (down_prev (by omega : 2 ≤ i) (by simpa only [Nat.one_mul] using h'))
    have hw := he i hi (by omega) hg (reset_large (by omega) hg)
    exact hw.not_ge (h.three_primes (by omega) (by omega) hg)
  have ht := down_count (by omega : z ≤ q) hb
  have hv := Nat.mul_le_mul_right (Q 2 q)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (downSet 2 z q).card ≤ 7))
  rw [one_pow,Nat.one_mul] at ht
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.down_eight
