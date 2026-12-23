import A211384Track22RecoverFirstFew

/-!
# Excluding prime powers and all semiprimes at the forced large jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.exclude_two (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 4419 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z) :
    (∀ p k : ℕ, p.Prime → 2*z-1 ≠ p*p^k) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → 2*z-1 ≠ p*q) := by
  have hm := h.jump_large hd hp hz hu hf
  have hn := h.corner.1
  constructor
  · intro p k hh he
    have ha := first_unit_power hh (by omega : p*p^k < 2*z)
    rw [he] at hm
    omega
  intro p q hh hi he
  have ha := semi_mod (prime_iff.mpr hh) (prime_iff.mpr hi)
  have hb := (h.strict_six hd).under_two hz (by omega) hh.two_le hi.two_le (by omega)
  rw [he] at hm
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.exclude_two
