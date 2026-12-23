import A211384Track22RecoverOddShift

/-!
# A stronger polynomial saving for separated intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem pack_power (hp : 2 ≤ p) (k : ℕ) :
    (3*p)^(16*k) ≤ (3^5)^16*p^(8*(stages k+1)) := by
  by_cases hb : 5 ≤ k
  · induction k,hb using Nat.le_induction with
    | base =>
      rw [Nat.mul_pow, ← Nat.pow_mul 3, Nat.mul_comm 5 16]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < p) (by decide))
    | succ k hk ih =>
      rw [Nat.mul_succ, Nat.pow_add (3*p), stages_succ,
        show stages k + (k+1)+1 = stages k+1+(k+1) by omega,
        Nat.mul_add 8, Nat.pow_add p, ← Nat.mul_assoc]
      apply Nat.mul_le_mul ih
      have hh : 3*p ≤ p^3 := by
        rw [Nat.pow_succ p 2]
        exact Nat.mul_le_mul_right _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hp _))
      exact (Nat.pow_le_pow_left hh _).trans (by
        rw [← Nat.pow_mul];exact Nat.pow_le_pow_right (by omega : 0 < p) (by omega))
  rw [Nat.mul_pow, ← Nat.pow_mul 3]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by omega : 0 < p) (by interval_cases k <;> decide))

theorem inner_price (hp : 2 ≤ p) (hf : p^(stages k+1) ≤ 2*y)
    (hw : (2^128)^4 ≤ w) (hy : w ≤ 21*y) :
    8*w^4*(4413*(3*p)^k)^16 ≤ y^16 := by
  have hg : 2^125 ≤ y := by omega
  have hh : 8*21^4*4413^16*(3^5)^16*2^8 ≤ y^4 :=
    (by decide +kernel : 8*21^4*4413^16*(3^5)^16*2^8 ≤ (2^125)^4).trans
      (Nat.pow_le_pow_left hg _)
  have hs := pack_power hp k
  rw [Nat.mul_comm 8, Nat.pow_mul p, Nat.mul_comm 16, Nat.pow_mul (3*p)] at hs
  have hl := hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 8))
  rw [Nat.mul_pow 4413]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hy 4))
    (Nat.mul_le_mul_left _ hl)).trans
  exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right (y^12) hh).trans
    (le_of_eq (by ring)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.pack_power
#print axioms A211384Rounding.LastFall.inner_price
