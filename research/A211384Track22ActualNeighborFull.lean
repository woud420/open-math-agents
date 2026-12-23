import A211384Track22ActualNeighborBoth

/-!
# Pinning descent to the unique crossing of a fixed multiple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem locate_upper (ha : a (p*(i-1)) < c) (hb : c ≤ a (p*i))
    (hc : a (p*(j-1)) < c) (hd : c ≤ a (p*j)) : i = j := by
  rcases Nat.lt_trichotomy i j with he|he|he
  · have := term_mono (Nat.mul_le_mul_left p (show i ≤ j-1 by omega))
    omega
  · exact he
  have := term_mono (Nat.mul_le_mul_left p (show j ≤ i-1 by omega))
  omega

theorem located_descent (h : Peak p q z) (hx : 2 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x ≤ b) (hb : b < Q p z)
    (hw : Q p (x+2*z)*(a (x+2*z)-a x) < a x)
    (ha : a (p*(i-1)) < (b+1)*a x) (hc : (b+1)*a x ≤ a (p*i))
    (ht : a (p*i)%a x < accumulated (rowMinimum (p*q*z) p x) x (i-x)) :
    Earlier (p*q*z) := by
  have hp := h.pair.left.large
  by_contra he
  obtain ⟨w,hu,hv,h₁,h₂,h₃⟩ := recovery_row h hx hy hl hb he
  have hh := narrow_order (by omega : x+w ≤ x+2*z) (le_refl (Q p (x+2*z)))
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (term_mono (by omega : x ≤ x+w)) _)).trans_lt
      (hw.trans_le (term_mono (by omega : x ≤ x+w))))
  have hs := (Nat.mul_le_mul hh
    (Nat.sub_le_sub_right (term_mono (by omega : x+w ≤ x+2*z)) (a x))).trans_lt hw
  obtain ⟨hd,hg⟩ := short_crossing_exact (by omega : 0 < p) (by omega : 0 < x)
    (by omega : x < x+w) h₁ h₂ hs
  have hu' := locate_upper ha hc hd hg
  rw [hu',Nat.add_sub_cancel_left] at ht
  exact ht.not_ge (h₃.resolve_left hs.not_ge).2.2

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.locate_upper
#print axioms A211384Rounding.LastFall.located_descent
