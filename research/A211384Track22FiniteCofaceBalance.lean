import A211384Track22FiniteCofaceLast

/-!
# Exact criterion using only the charged parts of the earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_balance (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    K q (p*z)*faceDebits p q z z=Q q z*faceCredits p q z z := by
  rw [←face_ratio_last hp hq hz he ha hb]
  exact face_net (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large)
    (Nat.zero_lt_of_lt hz) z

theorem face_equiv (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    Q q (p*z)<Q q z ↔ multiplier (p*q*z)*faceCredits p q z z<faceDebits p q z z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  rw [←Nat.mul_lt_mul_right (face_debits_pos (p:=p) (q:=q) (n:=z) hp' hz'),
    corner_num_greedy hq.large hp' hz',Nat.mul_comm q p,Nat.mul_assoc (multiplier ..),
    face_balance hp hq hz he ha hb,Nat.mul_left_comm]
  exact Nat.mul_lt_mul_left (q_pos hq' hz')

theorem face_denominator (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z=residual (faceDebits p q z z) (faceCredits p q z z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hd := face_debits_pos (p:=p) (q:=q) (n:=z) hp' hz'
  have hw := q_pos hq' hz'
  rw [need_symm,need_eq hq.large hp' hz',←residual_scale hw hd,
    face_balance hp hq hz he ha hb,Nat.mul_comm (Q q z) (faceDebits ..),
    Nat.mul_comm (Q q z) (faceCredits ..),residual_scale hd hw]

end A211384Rounding
#print axioms A211384Rounding.face_balance
#print axioms A211384Rounding.face_equiv
#print axioms A211384Rounding.face_denominator
