import A211384Track22RecoverScaleFactors

/-!
# Excluding prime powers and semiprimes at any earlier reset above twice the preceding term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.reset_support (h : FirstTie n z x y) (hi : 300 ≤ i) (hl : i < n)
    (hg : 2*a (i-1) < a i) :
    (∀ p k : ℕ, p.Prime → i ≠ p*p^k) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → i ≠ p*q) := by
  have he := (sudden_reset (by omega : 2 ≤ i-1) (by rwa [Nat.sub_add_cancel (by omega)])).1
  rw [Nat.sub_add_cancel (by omega)] at he
  constructor
  · intro p k hp hf
    have := first_unit_power hp (show p*p^k < 2*(i-1) by omega)
    rw [←hf] at this
    omega
  intro p q hp hq hf
  have hh := h.product_below hp hq (by omega) (by omega)
  have ht := semi_mod (prime_iff.mpr hp) (prime_iff.mpr hq)
  rw [←hf] at hh ht
  omega

theorem BestTie.twin_factors (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hz : 299 ≤ z) :
    (∀ p k : ℕ, p.Prime → z+1 ≠ p*p^k) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → z+1 ≠ p*q) := by
  have := h.floor
  exact h.reset_support (by omega) (by omega)
    (by rw [Nat.add_sub_cancel];exact (h.twin_surge hp hq).1)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.reset_support
#print axioms A211384Rounding.LastFall.BestTie.twin_factors
