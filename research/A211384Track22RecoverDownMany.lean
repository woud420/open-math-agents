import A211384Track22RecoverDownTriple

/-!
# A quantified alternative to having eight drops at indices with an extra factor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.simple_trade (h : FirstTie n z x y)
    (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n) (hl : u ≤ v)
    (hh : ∀ i ∈ downSet p u v \ simpleDrops p u v, Q p (i-1) ≤ 2*Q p i) :
    (131072-(simpleDrops p u v).card)*Q p u ≤
      131072*2^(downSet p u v \ simpleDrops p u v).card*Q p v := by
  have hs := h.simple_sum hp hu hv
  have hg := down_cost hl hh
  rw [downLevel,downScale] at hg
  have ht := Nat.mul_le_mul_left 131072 hg
  rw [Nat.sub_mul,Nat.mul_assoc]
  omega

theorem FirstTie.tri_many (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838 ≤ z) (hu : 4*z ≤ 3*q) :
    37866 ≤ (simpleDrops 2 z q).card ∨
    8 ≤ (downSet 2 z q \ simpleDrops 2 z q).card ∨
    ∃ i ∈ downSet 2 z q, ShiftTriple i ∧ 2*Q 2 i < Q 2 (i-1) ∧
      2*a (i-1) < a i ∧ a i = modulus i ∧ 3 ≤ i.primeFactors.card := by
  have hn := h.binary.1
  have hh := (h.tri_paid hp hz hu).1.trans_le h.binary.2
  by_cases h₁ : 37866 ≤ (simpleDrops 2 z q).card
  · exact .inl h₁
  right
  by_cases h₂ : 8 ≤ (downSet 2 z q \ simpleDrops 2 z q).card
  · exact .inl h₂
  right
  by_contra! he
  have hb (i) (hi : i ∈ downSet 2 z q \ simpleDrops 2 z q) : Q 2 (i-1) ≤ 2*Q 2 i := by
    obtain ⟨ha,hs⟩ := mem_sdiff.mp hi
    obtain ⟨hl,ht,_⟩ := downSet_mem.mp ha
    have hx : ShiftTriple i := by
      by_contra hh'
      exact hs (simpleDrops_iff.mpr ⟨ha,hh'⟩)
    by_contra! hm
    have hg : 2*a (i-1) < a i := by
      by_contra! h'
      have hv := down_prev (p:=2) (by omega : 2 ≤ i)
        (by simpa only [Nat.one_mul] using h' : 1*a i ≤ 2*a (i-1))
      omega
    have hw := he i ha hx hm hg (reset_large (by omega) hg)
    exact hw.not_ge (h.three_primes (by omega) (by omega) hg)
  have ht := h.simple_trade (by decide) hz (by omega) (by omega) hb
  have hs := Nat.mul_le_mul_right (Q 2 z)
    (by omega : 93207 ≤ 131072-(simpleDrops 2 z q).card)
  have hv := Nat.mul_le_mul_right (Q 2 q) (Nat.mul_le_mul_left 131072
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : (downSet 2 z q \ simpleDrops 2 z q).card ≤ 7)))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.simple_trade
#print axioms A211384Rounding.LastFall.FirstTie.tri_many
