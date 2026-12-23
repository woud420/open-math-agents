import A211384Track22RecoverFrontPrice

/-!
# A prime successor at a binary failure forces an earlier jump on four primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.binary_unit (h : FirstTilt n z (2*z) y) (hy : 3*(z+1) ≤ y)
    (he : a (z+1) = a z+1) :
    dropAt z y*a z+3 ≤ Q 2 y ∧
    ∃ u, 1 < u ∧ u ≤ z ∧ EarlierSquares u ∧ a u*a u < a (2*u) ∧
      (2^17 ≤ u.log2 →
        ∃ i p t, u ≤ 21*i ∧ i ≤ u ∧ i < p*t ∧ p*t ≤ 2*i ∧ p*t < y ∧
          TieLeast p (p*t) ∧ 3 ≤ (t.primeFactors.erase p).card ∧
          a i^2 < 8*u^4*(a (p*t)-a (p*t-1))) := by
  obtain ⟨hu,hd,_⟩ := h.binary_span hy
  obtain ⟨hg,hh⟩ := move_unit (by decide) h.base hu hd he
  obtain ⟨u,h₁,h₂,h₃,h₄,h₅⟩ := first_four h.prior
    (by have := h.floor;omega) h.base hh
  refine ⟨hg,u,h₁,h₂,h₃,h₄,fun hk => ?_⟩
  obtain ⟨i,p,t,hi,hl,ht,hs,hp,hc,hm,_⟩ := h₅ hk
  exact ⟨i,p,t,hi,hl,ht,hs,by omega,hp,hc,hm⟩

theorem FirstTilt.binary_next (h : FirstTilt n z (2*z) y)
    (hy : 3*(z+1) ≤ y) (hg : a (2*z) ≤ a z*a z) :
    ¬(z+1).Prime ∧ 2 ≤ a (z+1)-a z := by
  have hh : a (z+1) ≠ a z+1 := fun he => by
    obtain ⟨hu,hd,_⟩ := h.binary_span hy
    exact (move_unit (by decide) h.base hu hd he).2.not_ge hg
  refine ⟨fun hp => hh ?_,by have := increases z;omega⟩
  simpa only [Nat.add_sub_cancel] using prime_step (prime_iff.mpr hp) (by have := h.base;omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.binary_unit
#print axioms A211384Rounding.LastFall.FirstTilt.binary_next
