import A211384Track22RecoverDownPieces

/-!
# Arbitrarily many decreases outside prime powers or an arbitrarily large jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.down_pieces (h : FirstTie n z x y)
    (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n) (ht : v ≤ 3*u) (hl : u ≤ v)
    (hc : 0 < c) (hk : (otherFalls p u v).card ≤ k)
    (hh : ∀ i ∈ otherFalls p u v, Q p (i-1) ≤ c*Q p i) :
    Q p u ≤ (2*c)^k*(2*Q p v) := by
  apply piece_bound hc hl _ _ hk
  · intro i hi
    obtain ⟨ha,hb,_⟩ := downSet_mem.mp (otherFalls_iff.mp hi).1
    exact ⟨ha,hb,hh i hi⟩
  intro i j hi hij hj hs
  have he : otherFalls p i j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t hm
    obtain ⟨ht,ha⟩ := otherFalls_iff.mp hm
    obtain ⟨hx,hy,hg⟩ := downSet_mem.mp ht
    have := hs t (otherFalls_iff.mpr ⟨downSet_mem.mpr ⟨by omega,by omega,hg⟩,ha⟩)
    omega
  have hw := h.down_other hp (by omega : 8838 ≤ i) (by omega : j < n)
    (by omega) hij (by simp [he])
  rw [he,card_empty,pow_zero] at hw
  omega

theorem tri_arbitrary (c k : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 4*z ≤ 3*q →
    k < (otherFalls 2 z q).card ∨
    ∃ i ∈ otherFalls 2 z q, c*Q 2 i < Q 2 (i-1) ∧ c*a (i-1) < a i ∧
      a i = modulus i ∧ 3 ≤ i.primeFactors.card ∧ ShiftTriple i := by
  obtain ⟨u,hu⟩ := tri_uniform ((2*(c+2))^k*2)
  refine ⟨u+8838,?_⟩
  intro n z q h hp hz hq
  have hn := h.binary.1
  have hc := h.box.2
  have hh := (hu n z q h hp (by omega) hq).1.trans_le h.binary.2
  rw [Nat.mul_assoc] at hh
  by_cases h₁ : k < (otherFalls 2 z q).card
  · exact .inl h₁
  right
  by_contra! he
  apply hh.not_ge
  apply h.down_pieces (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  intro i hi
  obtain ⟨hl,ht,_⟩ := downSet_mem.mp (otherFalls_iff.mp hi).1
  by_contra! hx
  obtain ⟨h₀,h₁',h₂,h₃⟩ := h.big_down (by omega) (by omega) (by omega) hx
  exact he i hi ((Nat.mul_le_mul_right _ (Nat.le_add_right c 2)).trans_lt hx)
    ((Nat.mul_le_mul_right _ (Nat.le_add_right c 2)).trans_lt h₀) h₁' h₂ h₃

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.down_pieces
#print axioms A211384Rounding.LastFall.tri_arbitrary
