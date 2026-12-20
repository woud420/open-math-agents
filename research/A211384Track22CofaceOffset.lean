import A211384Track22CofaceBinaryIter

/-!
# Testing any earlier multiple against the pitch of a tall side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tall_offset (h : Prior n) (hp : IsPrime p) (hz : 1<z)
    (hn : p*z≤n) (ha : TallJump p z)
    (hd : 1<d) (hu : 0<u) (hv : 0<v)
    (ho : ¬2∣u ∨ ¬2∣v) (hi : z≤v*d) (hl : u*(v*d)<p*z) :
    a (z-1)*a (u*d)<7*K p z*a d := by
  have hh := h.face_shift hn hu hv ho hd (Nat.le_refl _) hi hl
  have ht := Nat.mul_lt_mul_of_pos_right ha (positive (Nat.zero_lt_of_lt hd))
  rw [←pitch hp.large (Nat.zero_lt_of_lt hz),←Nat.mul_assoc 7,Nat.mul_right_comm (7*_)] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_assoc]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hh)
  rw [←Nat.mul_assoc]
  exact ht

theorem Prior.tall_offset_small (h : Prior n) (hp : IsPrime p) (hz : 1<z)
    (hn : p*z≤n) (ha : TallJump p z)
    (hd : 1<d) (hd' : d<z) (hu : 0<u) (hv : 0<v)
    (ho : ¬2∣u ∨ ¬2∣v) (hi : z≤v*d) (hl : u*(v*d)<p*z) :
    a (u*d)<7*K p z := by
  have ht := h.tall_offset hp hz hn ha hd hu hv ho hi hl
  rw [Nat.mul_comm (a ..)] at ht
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ht
    (Nat.mul_le_mul_left _ (term_mono (by omega : d≤z-1))))

end A211384Rounding
#print axioms A211384Rounding.Prior.tall_offset
#print axioms A211384Rounding.Prior.tall_offset_small
