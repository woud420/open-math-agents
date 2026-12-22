import A211384Track22ActualLink
import A211384Track22ActualNext

/-!
# An interior binary obstruction before a prime-square unit step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem binary_product (hx : 2048 ≤ x) (hy : x ≤ y)
    (hs : a (x*y) ≤ credit*a x*a y) :
    ∃ j t, Binary j t ∧ 2^(j+1) ≤ x*y ∧ AtComposite 2 11 t (R 2 j) ∧
      (∀ p q, p.Prime → q.Prime → p*q=t → p ≤ q → p < 8) ∧
      R 2 j < R 2 (j-1) ∧ 25824426653 < modulus t := by
  obtain ⟨j,t,h,hh⟩ := critical twoPrime (by decide) (by decide) hx hy seed_start hs
  exact ⟨j,t,h,hh,binary_composite h,fun _ _ hp hq =>
    binary_off h (prime_iff.mpr hp) (prime_iff.mpr hq),h.ends.2,binary_big h⟩

theorem binary_prime_square (hp : p.Prime) (hl : 2048 ≤ p)
    (hu : OMA.S_oeis_a211384.a (p^2)=OMA.S_oeis_a211384.a (p^2-1)+1)
    (hs : orbitBowScale p (p^2) ≤ credit) :
    ∃ j t, Binary j t ∧ 2*t < p^2 ∧ 2048 < t ∧ ¬t.Prime ∧
      1 < OMA.S_oeis_a211384.a t - OMA.S_oeis_a211384.a (t-1) ∧
      (∀ q r, q.Prime → r.Prime → q*r=t → q ≤ r → q < 8) ∧
      R 2 j < R 2 (j-1) ∧ 25824426653 < modulus t := by
  rw [←a_eq,←a_eq] at hu
  have hh := (square_price hp (by omega) hu).2.trans (Nat.mul_le_mul_right _ hs)
  rw [sq,sq,←Nat.mul_assoc] at hh
  obtain ⟨j,t,h,hw,ht,he,hr,hm⟩ := binary_product hl le_rfl hh
  rw [Nat.pow_succ'] at hw
  have hv := (Nat.mul_lt_mul_of_pos_left h.hi (by decide : 0 < 2)).trans_le hw
  rw [←sq] at hv
  simp only [←a_eq]
  exact ⟨j,t,h,hv,ht.base,ht.comp,ht.jump,he,hr,hm⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_product
#print axioms A211384Rounding.LastFall.binary_prime_square
