import A211384Track22RecoverInnerThirty

/-!
# The remaining factor covers the square of the weight
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem close_eighth (h : Prior n) (hn : z < n) (hw : (2^128)^4 ≤ w)
    (ht : w ≤ 210*z) : (8*w^4)^2 ≤ a z := by
  have hg : 2^125 ≤ z := by omega
  have he := lower_nineteen h (by omega : 0 < z) hn
  have hh : 11786^19*(8*210^4)^2 ≤ z^11 :=
    (by decide +kernel : 11786^19*(8*210^4)^2 ≤ (2^125)^11).trans (Nat.pow_le_pow_left hg _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 11786^19 by decide +kernel)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ht 4)) 2)).trans
  exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right (z^8) hh).trans
    (by rw [←Nat.pow_add];exact he))

theorem EarlierSquares.inner_thirty (hs : EarlierSquares w) (h : Prior n)
    (hn : y < n) (hw : (2^128)^4 ≤ w) (hy : w ≤ 21*y) (hu : y < w)
    (hd : 0 < d) (hl : 18*d ≤ y) (ht : y < 30*d)
    (he : (15*d).primeFactors.erase 2 = {5,3}) :
    8*w^4*modulus (30*d) ≤ a y^2 := by
  have hh := hs.thirty h hn hu hd hl he
  have hk := close_eighth h (by omega : 3*d < n) hw (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_comm (8*w^4),Nat.mul_pow]
  exact (Nat.mul_le_mul_left _ hk).trans hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.close_eighth
#print axioms A211384Rounding.LastFall.EarlierSquares.inner_thirty
