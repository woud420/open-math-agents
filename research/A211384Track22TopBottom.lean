import A211384Track22TopCubic

/-!
# A sufficient condition using only the base modulus and the last available multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def jumpBound (p q z : Nat) :=
  slots p q z*modulus z≤(4*(slots p q z+1)^3-slots p q z)*a (z-1)

theorem Crossing.slot_failure (h : Crossing p q z) (hs : share p q z (a (z-1)+2))
    (hb : jumpBound p q z) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  apply h.one_side hs
  rintro ⟨hp,hq⟩
  have hf := h.reset hp hq (proposal_pos (a:=a) (i:=z) (d:=1) (z:=z))
  have hh := h.cubic_jump hs hf
  have hl := Nat.pow_le_pow_right (by omega : 0<slots p q z+1) (by decide : 1≤3)
  rw [Nat.pow_one] at hl
  have hx := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul h.slots_ge (step_le h.hz))
  unfold jumpBound at hb
  rw [Nat.sub_mul] at hb
  rw [Nat.mul_add] at hx
  have := Nat.mul_le_mul_right (a (z-1))
    (by omega : slots p q z≤4*(slots p q z+1)^3)
  omega

theorem Crossing.large_by_floor (h : Crossing p q z) (hs : share p q z (a (z-1)+2))
    (hf : (test p q z).fits (proposal a z 1 z))
    (hk : 0<k) (hh : (k-1)*modulus (p*q*z)≤a (p*q*z-1)) :
    4*(k+1)^2*a (z-1)<a z := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hl := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hm := Nat.le_trans (greedy_floor (by omega) hk hh) h.slots_ge
  have hi := h.base_cost hs hf (by omega : k+1≤slots p q z+1)
  have hg := (drop_iff hp hq hz).mp h.drop
  apply Nat.lt_of_mul_lt_mul_left (a:=G p q z)
  rw [Nat.pow_two,←Nat.mul_assoc,Nat.mul_comm (G ..) (4*_)]
  exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt hg))

end A211384Rounding
#print axioms A211384Rounding.Crossing.slot_failure
#print axioms A211384Rounding.Crossing.large_by_floor
