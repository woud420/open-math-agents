import A211384Track22RecoverTriEnd

/-!
# The endpoint is impossible with both a strict loss and an even prime term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_cost (h : FirstTie n z (2*z) (3*q))
    (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q)
    (hm : modulus (3*q) ≤ 2*a q) :
    Q 2 (3*q) = Q 2 z ∧ Q 2 (3*q-1) = Q 2 z+1 := by
  have hg := h.tri_strong (by omega : 2 < (2*z+2)/3) (by omega) (by omega) hu
  have hv := Nat.mul_le_mul_right (a q) (show Q 2 z+1+2-1 ≤ Q 3 q by omega)
  rw [quot] at hv
  obtain ⟨_,hd,hj,_⟩ := h.tri_chain (by omega)
  have hh := full_price (by omega) (show Q 2 z+1 ≤ Q 2 (3*q-1) by omega) (by omega) hm hv
  omega

theorem FirstTie.tri_even (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q) (he : 2 ∣ a q) :
    Q 2 (3*q) = Q 2 z ∧ Q 2 (3*q-1) = Q 2 z+1 := by
  have hm := Nat.mul_le_mul_right (a q) (half_price hp he)
  rw [pitch (by decide) hp.pos] at hm
  exact h.tri_cost hz hu hm

theorem FirstTie.tri_odd (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) : ¬2 ∣ a q :=
  fun he => hd.ne (h.tri_even hp hz hu he).1

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_cost
#print axioms A211384Rounding.LastFall.FirstTie.tri_even
#print axioms A211384Rounding.LastFall.FirstTie.tri_odd
