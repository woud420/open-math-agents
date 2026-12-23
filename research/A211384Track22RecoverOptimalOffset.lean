import A211384Track22RecoverOptimalFit

/-!
# The small offsets of a prime endpoint and the resulting quotient recovery
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.prime_upper (h : BestTie n z x y) (hp : x.Prime)
    (hq : y.Prime) (hl : x ≤ y) (hx : 3*z ≤ x) (hs : 2*s=y-1) :
    x=3*z+2 ∨ (Q 2 (s+1) < Q 2 s ∧ Q 2 s < Q 2 (3*s)) := by
  have hz := h.after_two
  have ht := h.right
  have ho := (h.prime_spread hp hq hl).2
  have h₀ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have h₁ := orbit_even_pred (prime_iff.mpr hq) (by omega)
  have hy : x+2 ≤ y := by omega
  have h₃ : ¬3 ∣ x := by
    intro he
    have := (Nat.dvd_prime hp).mp he
    omega
  have h₄ : x ≠ 3*z+1 := by
    intro he
    have ha := h.remainder (by decide : 2 ≤ 3) (by omega : 3*z < x)
    have hh := strict_copy ha.2.2 ha.1 (by omega) h.contact
    have hg := prime_step (prime_iff.mpr hp) (by omega)
    rw [show x-1=3*z by omega] at hg
    have := positive (by omega : 0 < z)
    omega
  by_cases he : x=3*z+2
  · exact .inl he
  have hf : 3*z+4 ≤ x := by omega
  obtain ⟨_,hi,hb,hu,hh,hg⟩ := h.prime_position hf hy hs
  exact .inr (h.prime_split hp hq hl hx hs hi hb hu hh hg (h.prime_fit hf hy hs))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_upper
