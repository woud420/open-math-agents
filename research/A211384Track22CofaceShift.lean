import A211384Track22CofaceCorner
import A211384Track22Row

/-!
# Moving a pair of deletions below the predecessor index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.face_shift (h : Prior n) (hn : z≤n) (hu : 0<u) (hv : 0<v)
    (ho : ¬2∣u ∨ ¬2∣v) (hd : 1<d)
    (hi : i≤u*d) (hj : j≤v*d) (hl : u*(v*d)<z) :
    a i*a j≤a (z-1)*a d :=
  Nat.le_trans (Nat.mul_le_mul (term_mono hi) (term_mono hj))
    (Nat.le_trans (h.product hu hv hd ho (Nat.lt_of_lt_of_le hl hn))
      (Nat.mul_le_mul_right _ (term_mono (by omega))))

def faceShift (r x : Nat) := x+(2*x/(r-2)+1)

theorem face_shift_room (hr : 3≤r) (hs : r≤s) (hx : s≤x) :
    1<faceShift r x ∧ r*x≤(r-2)*faceShift r x ∧ s*x≤(s-2)*faceShift r x ∧
    (r-2)*((s-2)*faceShift r x)<r*(s*x) := by
  have hd : 0<r-2 := by omega
  have hl := Nat.lt_mul_div_succ (2*x) hd
  have hu := Nat.mul_div_le (2*x) (r-2)
  have h₀ : 2*x≤r*x := Nat.mul_le_mul_right _ (by omega)
  have h₁ : r*x≤(r-2)*faceShift r x := by
    rw [faceShift,Nat.mul_add,Nat.sub_mul r 2 x]
    omega
  have h₂ : s*x≤(s-2)*faceShift r x := by
    have hv := Nat.le_trans (Nat.le_of_lt hl) (Nat.mul_le_mul_right _ (show r-2≤s-2 by omega))
    rw [faceShift,Nat.mul_add,Nat.sub_mul s 2 x]
    omega
  refine ⟨Nat.lt_of_lt_of_le (by omega : 1<x) (Nat.le_add_right ..),h₁,h₂,?_⟩
  have hv : (r-2)*faceShift r x≤r*x+(r-2) := by
    rw [faceShift,Nat.mul_add,Nat.mul_succ,Nat.sub_mul r 2 x]
    omega
  rw [Nat.mul_left_comm]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (s-2) hv)
  rw [Nat.mul_add,Nat.sub_mul s 2 (r*x),Nat.mul_left_comm r s]
  have hy : (s-2)*(r-2)≤r*x := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hz := Nat.mul_pos (show 0<r by omega) (show 0<x by omega)
  have hw : 2*(r*x)≤s*(r*x) := Nat.mul_le_mul_right _ (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.face_shift
#print axioms A211384Rounding.face_shift_room
