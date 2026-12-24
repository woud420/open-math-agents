import A211384Track22RecoverHalfRange

/-!
# Distinct earlier rises or exceptional drops at triple products
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem tri_lift (c k : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 4*z ≤ 3*q →
    (∃ i ∈ liftDown 2 z q, Q 2 (i/2) < 32*(liftDown 2 z q).card) ∨
    k < (tripleDown 2 z q).card ∨
    ∃ i ∈ tripleDown 2 z q, c*Q 2 i < Q 2 (i-1) ∧ c*a (i-1) < a i ∧
      a i = modulus i ∧ 3 ≤ i.primeFactors.card := by
  obtain ⟨u,hu⟩ := tri_uniform ((2*(c+2))^k*2)
  refine ⟨u+8838*8838,?_⟩
  intro n z q h hp hz hq
  have hn := h.binary.1
  have hc := h.box.2
  have hh := (hu n z q h hp (by omega) hq).1.trans_le h.binary.2
  rw [Nat.mul_assoc] at hh
  by_contra! he
  obtain ⟨hm,hk,he⟩ := he
  apply hh.not_ge
  apply h.lift_range (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) hk _ hm
  intro i hi
  obtain ⟨hl,ht,_⟩ := downSet_mem.mp (otherFalls_iff.mp (tripleDown_iff.mp hi).1).1
  by_contra! hx
  obtain ⟨h₀,h₁',h₂,_⟩ := h.big_down (by omega) (by omega) (by omega) hx
  exact (he i hi ((Nat.mul_le_mul_right _ (Nat.le_add_right c 2)).trans_lt hx)
    ((Nat.mul_le_mul_right _ (Nat.le_add_right c 2)).trans_lt h₀) h₁').not_ge h₂

theorem tri_lift_counts (b c k : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 4*z ≤ 3*q →
    b < (liftDown 2 z q).card ∨ k < (tripleDown 2 z q).card ∨
    ∃ i ∈ tripleDown 2 z q, c*Q 2 i < Q 2 (i-1) ∧ c*a (i-1) < a i ∧
      a i = modulus i ∧ 3 ≤ i.primeFactors.card := by
  obtain ⟨u,hu⟩ := tri_lift c k
  obtain ⟨t,ht⟩ := record_before (32*b)
  refine ⟨u+2*t+3,?_⟩
  intro n z q h hp hz hq
  rcases hu n z q h hp (by omega) hq with ⟨i,hi,hv⟩|hs
  · obtain ⟨hl,hh,_⟩ := downSet_mem.mp (otherFalls_iff.mp (liftDown_iff.mp hi).1).1
    have hn := h.binary.1
    have := ht _ _ _ _ (i/2) h (by omega) (by omega)
    exact .inl (by omega)
  exact .inr hs

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.tri_lift
#print axioms A211384Rounding.LastFall.tri_lift_counts
