import A211384Track22CofaceIncrement
import A211384Track22FiniteCofaceDescent
import A211384Track22FiniteShareLoss

/-!
# Assigning each denominator factor to its first divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def facePart (p z k n : Nat) := residual (faceBefore p z n) k
def facePiece (p z k i : Nat) :=
  residual (cofaceFree p z i) (k*facePart p z k i)

theorem face_before_pos (hp : 0<p) (hz : 0<z) : 0<faceBefore p z n :=
  Nat.pos_of_mul_pos_right (face_base_pos (n:=n) hp hz)

theorem face_part_pos (hp : 0<p) (hz : 0<z) : 0<facePart p z k n :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (face_before_pos hp hz)

theorem face_piece_pos (hp : 0<p) (hi : 0< i) : 0<facePiece p z k i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (coface_free_pos hp hi)

theorem face_piece_eq (hp : 0<p) (hz : 0<z) (hk : 0<k) (hi : 0< i) :
    facePiece p z k i=residual (faceInput p z i) (residual k (faceBefore p z i)) :=
  (face_increment_eq (coface_free_pos hp hi) (face_before_pos hp hz) hk).symm

theorem face_piece_charge (hp : IsPrime p) (hz : 0<z) (hk : 0<k)
    (hi : CornerIndex z i) : facePiece p z k i∣multiplier (p*i) := by
  rw [face_piece_eq (Nat.zero_lt_of_lt hp.large) hz hk hi.1]
  exact Nat.dvd_trans (residual_dvd ..) (face_input_charge hp hz hi)

theorem face_piece_mul (hp : 0<p) (hz : 0<z) (hk : 0<k) (hi : CornerIndex z i) :
    facePiece p z k i*facePart p z k i=facePart p z k (i+1) := by
  rw [facePiece,facePart,face_increment_mul (coface_free_pos hp hi.1)
    (face_before_pos hp hz) hk,facePart,faceBefore,faceBefore,face_prefix_step hz hi,
    faceOld,faceOld,Finset.lcm_insert]
  rfl

end A211384Rounding
#print axioms A211384Rounding.face_before_pos
#print axioms A211384Rounding.face_part_pos
#print axioms A211384Rounding.face_piece_pos
#print axioms A211384Rounding.face_piece_eq
#print axioms A211384Rounding.face_piece_charge
#print axioms A211384Rounding.face_piece_mul
