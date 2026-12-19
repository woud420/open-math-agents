import A211384Track22FaceRatio

/-!
# Comparing three earlier increases with one another
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

def Concentrated (p q r s x : Nat) :=
  value p q x*(a (p*q*(r*x))*a (p*q*(s*x))) ≤
    a (p*q*x)*(value p q (r*x)*value p q (s*x))

theorem face_cross (p q r s x : Nat) :
    value r s (p*q*x)*a (p*q*x)=a (p*q*(r*x))*a (p*q*(s*x)) := by
  rw [value,Nat.mul_right_comm,quot,Nat.mul_left_comm r (p*q),Nat.mul_left_comm s (p*q)]

theorem face_compare (hx : 0<x) (hp : 0<p) (hq : 0<q)
    (he : value p q (r*(s*x))*value p q x=value p q (r*x)*value p q (s*x)) :
    Concentrated p q r s x ↔ value r s (p*q*x)≤value p q (r*(s*x)) := by
  have h₁ := Nat.mul_pos (q_pos hp hx) (positive (Nat.mul_pos hq hx))
  have h₂ := positive (Nat.mul_pos (Nat.mul_pos hp hq) hx)
  rw [Concentrated,←face_cross,←he,Nat.mul_comm (value p q (r*(s*x))),
    Nat.mul_left_comm (a (p*q*x)),Nat.mul_comm (a (p*q*x))]
  exact ⟨fun h=>Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h h₁) h₂,
    fun h=>Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)⟩

theorem Peak.face_compare (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hi : r≠s) (hx : 1<x) (he : Q r (s*x)=Q r x) (hf : Q r (s*(p*x))=Q r (p*x))
    (hg : Q r (s*(q*x))=Q r (q*x)) : Concentrated p q r s x := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := hr.large
  have hw := hs.large
  apply (A211384Rounding.face_compare (by omega) (by omega) (by omega)
    (face_value (by omega) (by omega) (by omega) he hf hg)).mpr
  exact h.best r s (p*q*x) ⟨hr,hs,by omega⟩ (Nat.lt_of_lt_of_le hx
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))) (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.face_cross
#print axioms A211384Rounding.face_compare
#print axioms A211384Rounding.Peak.face_compare
