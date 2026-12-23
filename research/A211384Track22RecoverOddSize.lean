import A211384Track22RecoverOddCancel

/-!
# The uncancelled factor exceeds the whole length at close primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem close_size (hs : p ≤ s) (ht : 0 < t) (hr : r < p*s) :
    p*(s*(r*t)) ≤ ((s*t)*(s*t)*(s*t))*(s*t) := by
  have hu := Nat.le_mul_of_pos_right s ht
  have hw := Nat.mul_le_mul_right (s*t) (hr.le.trans (Nat.mul_le_mul_right _ hs))
  have hl := Nat.mul_le_mul (hs.trans hu) hw
  rw [Nat.mul_left_comm s r]
  refine hl.trans ?_
  apply le_trans (Nat.mul_le_mul_left (s*t) (Nat.mul_le_mul_right (s*t)
    (Nat.mul_le_mul hu hu)))
  exact le_of_eq (by ac_rfl)

theorem close_term (h : Prior n) (hn : w < n) (hw : 2^68 ≤ w) (hy : y ≤ w)
    (ht : w ≤ y*y*y*y) : 2*w ≤ a y := by
  have hg : 80000 ≤ y := by
    by_contra! he
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul he.le he.le) he.le) he.le
    omega
  have he := gap_estimate h (by decide : 0<1) (by omega : 1 ≤ y) (hy.trans_lt hn)
  rw [show a 1=1 by decide,Nat.mul_one] at he
  have hh : 4413^16*2 ≤ y^12 :=
    (by decide +kernel : 4413^16*2 ≤ 80000^12).trans (Nat.pow_le_pow_left hg _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4413^16 by decide +kernel)
  rw [←Nat.mul_assoc]
  apply (Nat.mul_le_mul hh ht).trans
  rw [show y*y*y*y=y^4 by ring,←Nat.pow_add]
  exact (Nat.pow_le_pow_left (Nat.le_add_right _ 1470) _).trans he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.close_size
#print axioms A211384Rounding.LastFall.close_term
