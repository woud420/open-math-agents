import A211384Track22RecoverInnerOdd

/-!
# A quadratic estimate for the last even triple in the shorter interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem thirty_mod (hd : 0 < d) (he : (15*d).primeFactors.erase 2 = {5,3}) :
    modulus (30*d)*a (3*d)*a (5*d) ≤ a (6*d)*a (10*d)*a (15*d) := by
  have ht := triple_mod twoPrime (by decide : 0<3) (by decide : 0<5) (by decide) hd
    (by rw [←Nat.mul_assoc 3 5];exact he)
  rw [←Nat.mul_assoc 3 5,←Nat.mul_assoc 2 (3*5),←Nat.mul_assoc 2 3 d,
    ←Nat.mul_assoc 2 5] at ht
  exact ht

theorem EarlierSquares.thirty (hs : EarlierSquares w) (h : Prior n)
    (hn : y < n) (hy : y < w) (hd : 0 < d) (hl : 18*d ≤ y)
    (he : (15*d).primeFactors.erase 2 = {5,3}) :
    modulus (30*d)^2*a (3*d) ≤ (a y^2)^2 := by
  have h₁ : a (6*d)*a (6*d) ≤ a y*a (2*d) :=
    h.origin_short_product (by decide : 0 < 3) (by decide : 0 < 3)
      (by omega : 1 < 2*d) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  have h₂ : a (10*d) ≤ a (5*d)^2 := by
    rw [show 10*d=2*(5*d) by omega]
    exact hs _ (by omega) (by omega)
  have ht := Nat.pow_le_pow_left (thirty_mod hd he) 2
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (term_mono (by omega :
    10*d ≤ y))) h₂) (Nat.pow_le_pow_left (term_mono (by omega : 15*d ≤ y)) 2)
  have hh := Nat.mul_le_mul_left (a y*a y*a (5*d)^2*a y^2)
    (term_mono (by omega : 2*d ≤ 3*d))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0 < 3*d))
    (Nat.pow_pos (positive (by omega : 0 < 5*d)) (n:=2)))
  apply (le_of_eq (by ring)).trans (ht.trans _)
  apply (le_of_eq (by ring)).trans (hx.trans _)
  exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.thirty_mod
#print axioms A211384Rounding.LastFall.EarlierSquares.thirty
