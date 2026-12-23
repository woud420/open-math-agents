import A211384Track22RecoverPrime

/-!
# A missed recovery has zero slack in its final quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem Miss.exact (h : Miss n p x w b) : Q p (x+w) = b+1 := by
  have hg := gap (show x ≤ x+w by omega)
  rw [Nat.add_sub_cancel_left] at hg
  have ha := prefix_greedy h.start w
  have hl := h.level
  by_contra! he
  have hs := Nat.mul_le_mul_left b (show w ≤ accumulated modulus x w by omega)
  have hd := h.small
  have ht := h.under
  have hi := Nat.mul_le_mul_left (b+1) (fees_at_most_two n x w)
  have hh := Nat.mul_le_mul (show b+2 ≤ Q p (x+w) by omega) hg
  rw [quot] at hh
  rw [show (b+1)*(2*w) = 2*(b*w)+2*w by ring] at hi
  rw [show (b+2)*(a x+w) = (b+1)*a x+a x+b*w+2*w by ring] at hh
  omega

theorem miss_iff (hx : 2 ≤ x) (hs : b*accumulated modulus x w < a x) :
    Miss n p x w b ↔ Q p (x+w) = b+1 ∧ a (x+w) < a x + accumulated (fee n) x w := by
  refine ⟨fun h => ⟨h.exact,h.shortfall⟩,?_⟩
  rintro ⟨he,hl⟩
  have hu := Nat.mul_lt_mul_of_pos_left hl (show 0 < b+1 by omega)
  rw [Nat.mul_add] at hu
  have hg := Nat.mul_le_mul_left (b+1) (term_mono (show x ≤ x+w by omega))
  have hq := quot p (x+w)
  rw [he] at hq
  rw [hq] at hu
  exact ⟨hx,hg.trans hq.le,hs,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.exact
#print axioms A211384Rounding.LastFall.miss_iff
