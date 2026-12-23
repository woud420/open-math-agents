import A211384Track22ActualRecoverLevels

/-!
# The doubling quotient at the midpoint of a narrow interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem short_span_order (hp : 0 < p) (hs : 1 < s)
    (hw : a (p*s)-a (p*(s-1)) ≤ a (s-1)) :
    Q p s ≤ Q p (s-1) := by
  by_contra! hl
  have ht := Nat.mul_le_mul_right (a (s-1)) (show Q p (s-1)+1 ≤ Q p s by omega)
  rw [Nat.add_mul,Nat.one_mul,quot] at ht
  have hh := Nat.mul_lt_mul_of_pos_left (strict_index (by omega : s-1 < s))
    (q_pos hp (by omega : 0 < s))
  rw [quot] at hh
  omega

theorem FirstTilt.six_half_span (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1) :
    stepTwo s + a (z-1) = 2*Q 2 z ∧
    12 ∣ stepTwo s ∧ 12 ≤ stepTwo s ∧
    stepTwo s+12 ≤ a (z-1) ∧ Q 2 s ≤ Q 2 (s-1) := by
  obtain ⟨hy,hl,hh⟩ := h.six_minimal_band hp hz hu hf
  have hw := (h.six_minimal_rise hp hz hu hf).2.1
  have he := (h.six_even hp hz hu).1
  have hk := (odd_prime_binary hp (by omega)).2
  have ht : stepTwo s+a (z-1)=2*Q 2 z := by
    rw [stepTwo,hs,show 2*(s-1)=3*z-3 by omega];exact hw
  have hv := term_mono (by omega : z-1 ≤ s-1)
  exact ⟨ht,by omega,by omega,by omega,short_span_order (by decide)
    (by omega) (show stepTwo s ≤ a (s-1) by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_span_order
#print axioms A211384Rounding.LastFall.FirstTilt.six_half_span
