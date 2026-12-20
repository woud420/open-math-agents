import A211384Track22FiniteCofaceBlock

/-!
# Earlier rises put a lower bound on the gcd after each prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_before_price (h : Peak p q (r*i)) (hr : 1<r) (hi : 1< i) :
    slots p q (r*i)*G p r i < faceTrim p (r*i) i*G p r (q*i) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hi' := Nat.zero_lt_of_lt hi
  have hr' := Nat.zero_lt_of_lt hr
  have hz := Nat.zero_lt_of_lt h.base
  have hd : CornerIndex (r*i) i := ⟨hi',lt_index hr hi',Nat.dvd_mul_left ..⟩
  have hh := h.before p q i h.pair hi (Nat.mul_lt_mul_of_pos_left hd.2.1 (Nat.mul_pos hp hq))
  have hv := coface_free_price hp hq hr' hi' hh
  have hl := h.symm.coface_cut hd
  rw [slots_swap] at hl
  apply Nat.lt_of_mul_lt_mul_left (a:=cofaceFree p (r*i) i)
  rw [Nat.mul_left_comm,Nat.mul_comm (cofaceFree ..) (faceTrim ..*_),
    Nat.mul_right_comm (faceTrim ..),face_trim_mul hp hz hd.2.2]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hv)
    (by
      rw [←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hl.1
        (Nat.gcd_pos_of_pos_left _ (q_pos hp (Nat.mul_pos hq hi'))))

end A211384Rounding
#print axioms A211384Rounding.face_before_price
