import A211384Track22RecoverOptimalOdd

/-!
# A pair of twin primes forces the central step to reset and the product to have residue minus one
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.twin_product (h : BestTie n z x (x+2))
    (hp : (x+2).Prime) : (x+1)^2=(n+1)*z ∧ z ∣ (x+1)^2 := by
  have hv := h.prime_tail hp (by omega)
  have hh := h.fit
  have ht : (x+1)^2=x*(x+2)+1 := by ring
  have he : (x+1)^2=(n+1)*z := by omega
  exact ⟨he,he.symm ▸ Nat.dvd_mul_left z (n+1)⟩

theorem BestTie.twin_reset (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) :
    2*a (x-1) ≤ a (x+1) ∧
    (a (x+1)=2*a (x-1) ∨ a (x+1)=modulus (x+1)) := by
  have hz := h.after_two
  have hx := h.left
  have hv := (h.prime_spread hp hq (by omega)).1
  rw [show x+2-1=x+1 by omega] at hv
  have ht := prime_odd_step hp (by omega)
  have hs := step_le (by omega : 3 ≤ x+1)
  rw [Nat.add_sub_cancel] at hs
  have hh := multiplier_eq (by omega : 0 < x+1)
  have hm := positive (by omega : 0 < x+1)
  refine ⟨hv,?_⟩
  rcases lt_or_ge (multiplier (x+1)) 2 with he|he
  · have hl : multiplier (x+1)=1 := by
      by_contra! he'
      rw [show multiplier (x+1)=0 by omega,Nat.zero_mul] at hh
      omega
    rw [hl,Nat.one_mul] at hh
    exact .inr hh.symm
  have := Nat.mul_le_mul_right (modulus (x+1)) he
  exact .inl (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_product
#print axioms A211384Rounding.LastFall.BestTie.twin_reset
