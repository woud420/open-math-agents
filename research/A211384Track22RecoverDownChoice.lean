import A211384Track22RecoverDownUniform

/-!
# No fixed simultaneous bound on the number and the size of the earlier falls
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.big_down (h : FirstTie n z x y)
    (hi : 8838 ≤ i) (hn : i < n) (hb : 2 ≤ b)
    (hh : b*Q p i < Q p (i-1)) :
    b*a (i-1) < a i ∧ a i=modulus i ∧ 3 ≤ i.primeFactors.card ∧ ShiftTriple i := by
  have hx : b*a (i-1) < a i := by
    by_contra! h'
    have hv := down_prev (p:=p) (by omega : 2 ≤ i)
      (by simpa only [Nat.one_mul] using h' : 1*a i ≤ b*a (i-1))
    omega
  have hr := (Nat.mul_le_mul_right (a (i-1)) hb).trans_lt hx
  have he := reset_large (by omega) hr
  refine ⟨hx,he,h.three_primes (by omega) hn hr,?_⟩
  by_contra ht
  have hs := h.simple_rate hi hn ht
  have hp := positive (by omega : 0 < i)
  omega

theorem tri_unbounded (c k : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 4*z ≤ 3*q →
    k < (downSet 2 z q).card ∨
    ∃ i ∈ downSet 2 z q, c*Q 2 i < Q 2 (i-1) ∧ c*a (i-1) < a i ∧
      a i = modulus i ∧ 3 ≤ i.primeFactors.card ∧ ShiftTriple i := by
  obtain ⟨u,hu⟩ := tri_uniform ((c+2)^k)
  refine ⟨u+8838,?_⟩
  intro n z q h hp hz hq
  have hn := h.binary.1
  have hh := (hu n z q h hp (by omega) hq).1.trans_le h.binary.2
  by_cases h₁ : k < (downSet 2 z q).card
  · exact .inl h₁
  right
  by_contra! he
  have hb (i) (hi : i ∈ downSet 2 z q) : 1*Q 2 (i-1) ≤ (c+2)*Q 2 i := by
    obtain ⟨hl,ht,_⟩ := downSet_mem.mp hi
    by_contra! hx
    rw [Nat.one_mul] at hx
    obtain ⟨h₀,h₁',h₂,h₃⟩ := h.big_down (by omega) (by omega) (by omega) hx
    have hw := he i hi ((Nat.mul_le_mul_right _ (Nat.le_add_right c 2)).trans_lt hx)
      ((Nat.mul_le_mul_right _ (Nat.le_add_right c 2)).trans_lt h₀) h₁' h₂
    exact hw h₃
  have ht := down_count (by omega : z ≤ q) hb
  have hv := Nat.mul_le_mul_right (Q 2 q)
    (Nat.pow_le_pow_right (by omega : 0 < c+2) (by omega : (downSet 2 z q).card ≤ k))
  rw [one_pow,Nat.one_mul] at ht
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.big_down
#print axioms A211384Rounding.LastFall.tri_unbounded
