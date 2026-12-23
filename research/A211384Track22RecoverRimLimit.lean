import A211384Track22RecoverRimLock

/-!
# The exact excess above the common product at six times the base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def rimExtra (p z x : ℕ) := a x-a (p*z)

def allowanceAt (z x y : ℕ) :=
  (Q 2 z*rimExtra 3 z y + Q 3 z*rimExtra 2 z x)*a z + rimExtra 2 z x*rimExtra 3 z y

theorem split_extra (hp : p*z ≤ x) :
    a x = Q p z*a z+rimExtra p z x := by
  rw [rimExtra,quot,Nat.add_sub_of_le (term_mono hp)]

theorem FirstTilt.over_limit (h : FirstTilt n z x y) :
    a n*a z < (Q 2 z*Q 3 z*a z)*a z + allowanceAt z x y := by
  have hh := h.loss
  rw [split_extra h.left,split_extra h.right] at hh
  unfold allowanceAt
  exact hh.trans_eq (by ring)

theorem FirstTilt.limit_floor (h : FirstTilt n z x y)
    (hb : allowanceAt z x y ≤ b*a z) :
    a n < Q 2 z*Q 3 z*a z + b := by
  have hh := h.over_limit.trans_le (Nat.add_le_add_left hb _)
  rw [←Nat.add_mul] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem FirstTilt.limit_both (h : FirstTilt n z x y)
    (hb : allowanceAt z x y ≤ a (2*z)*a z) :
    a n < Q 2 z*a (3*z)+a (2*z) ∧
    a n < Q 3 z*a (2*z)+a (2*z) := by
  have hh := h.limit_floor hb
  constructor
  · rwa [Nat.mul_assoc,quot] at hh
  rwa [Nat.mul_comm (Q 2 z),Nat.mul_assoc,quot] at hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.split_extra
#print axioms A211384Rounding.LastFall.FirstTilt.over_limit
#print axioms A211384Rounding.LastFall.FirstTilt.limit_floor
#print axioms A211384Rounding.LastFall.FirstTilt.limit_both
