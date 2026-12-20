import A211384Track22FiniteCofaceGrid

/-!
# The denominator after greedy cancellation as a product over pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceTotal (p q z b : Nat) :=
  ∏ i∈z.properDivisors, ∏ j∈z.properDivisors, faceCell p q z (faceLimit p q z b) i j

theorem face_total (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) (hd : 0<d) :
    faceTotal p q z d=residual (requirement p q z) d := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hk := Nat.mul_pos (pitch_pos hp.large (Nat.mul_pos hq' hz')) hd
  rw [faceTotal,need_eq hp.large hq' hz',←residual_cancel (q_pos hp' hz'),
    ←face_piece_prod hp hz hk he ha]
  apply Finset.prod_congr rfl
  intro i hi
  exact face_cell_row hp.large hq hz hd he hb ((corner_row_iff hz').mp hi)

theorem face_actual (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    faceTotal p q z (multiplier (p*q*z))=lossDiv p q z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  rw [need_greedy hp' hq' hz']
  exact face_total hp hq hz he ha hb
    (mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hq') hz'))

theorem face_total_one (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    faceTotal p q z 1=requirement p q z := by
  rw [face_total hp hq hz he ha hb Nat.zero_lt_one]
  simp [residual]

end A211384Rounding
#print axioms A211384Rounding.face_total
#print axioms A211384Rounding.face_actual
#print axioms A211384Rounding.face_total_one
