import A211384Track22CofaceCross
import A211384Track22FiniteCofacePieces

/-!
# The intersection of two consecutive increases in the divisor lists
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceRoom (p q z c i j : Nat) :=
  residual c (faceBefore p z i*faceBefore q z j)

def faceCell (p q z c i j : Nat) :=
  faceCross (faceInput p z i) (faceInput q z j) (faceRoom p q z c i j)

def faceRow (p q z c i j : Nat) :=
  residual (faceInput p z i) (faceRoom p q z c i j)

theorem face_cell_symm (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    faceCell p q z c i j=faceCell q p z c j i := by
  unfold faceCell faceRoom
  rw [face_cross_symm (face_input_pos hp hi) (face_input_pos hq hj),Nat.mul_comm]

theorem face_room_step (hp : 0<p) (hz : 0<z) (hc : 0<c) (hi : CornerIndex z i) :
    faceRoom p q z c (i+1) j=residual (faceRoom p q z c i j) (faceInput p z i) := by
  unfold faceRoom
  rw [←(face_prefix_mul (q:=1) hp Nat.zero_lt_one hz hi).1,Nat.mul_assoc,
    Nat.mul_comm (faceInput ..),residual_cancel hc]

theorem face_cell_step (hp : 0<p) (hq : 0<q) (hz : 0<z) (hc : 0<c)
    (hi : 0< i) (hj : CornerIndex z j) :
    faceCell p q z c i j*faceRow p q z c i j=faceRow p q z c i (j+1) := by
  rw [faceCell,faceRow,face_cross_mul (face_input_pos hp hi),faceRow]
  unfold faceRoom
  rw [←(face_prefix_mul (q:=1) hq Nat.zero_lt_one hz hj).1,
    Nat.mul_comm (faceInput ..),←Nat.mul_assoc,←residual_cancel hc]

end A211384Rounding
#print axioms A211384Rounding.face_cell_symm
#print axioms A211384Rounding.face_room_step
#print axioms A211384Rounding.face_cell_step
