import A211384Track22RecoverDownAlternatives

/-!
# A small relative jump unless a quotient rises at the larger prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem half_lift (hr : 1 < r) (hs : s.Prime) (ht : 3 ≤ s)
    (hh : Q r s ≤ Q r (s-1)) :
    a s * (a (r*s)-a (r*s-1)) ≤ a (r*s) := by
  have hx := prime_step (prime_iff.mpr hs) ht
  have hl := Nat.mul_le_mul_right (a (s-1)) hh
  rw [quot] at hl
  have hm := term_mono (show r*(s-1) ≤ r*s-1 by rw [Nat.mul_sub,Nat.mul_one];omega)
  have hv := quot r s
  rw [hx,Nat.mul_add,Nat.mul_one] at hv
  apply (Nat.mul_le_mul_left (a s) (by omega : a (r*s)-a (r*s-1) ≤ Q r s)).trans
  rw [Nat.mul_comm,quot]

theorem half_transfer (hp : 0 < p) (hr : 1 < r) (hs : s.Prime) (ht : 3 ≤ s) :
    Q p (r*s-1)*Q r (s-1)*(a s-1) < Q p (r*s)*Q r s*a s := by
  have hx := prime_step (prime_iff.mpr hs) ht
  have hl := lt_index hr hs.pos
  have hm := term_mono (show r*(s-1) ≤ r*s-1 by rw [Nat.mul_sub,Nat.mul_one];omega)
  rw [Nat.mul_assoc,show a s-1=a (s-1) by omega,quot,Nat.mul_assoc,quot,quot]
  have hh := Nat.mul_le_mul_left (Q p (r*s-1)) hm
  rw [quot] at hh
  exact hh.trans_lt (strict_index (Nat.mul_lt_mul_of_pos_left (by omega) hp))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.half_lift
#print axioms A211384Rounding.LastFall.half_transfer
