import A211384Track22FiniteCofaceRate

/-!
# Telescoping both products in divisor order
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceDebits (p q z n : Nat) :=
  ∏ i∈facePrefix z n, faceDebit p q z i
def faceCredits (p q z n : Nat) :=
  ∏ i∈facePrefix z n, faceCredit p q z i

theorem face_empty (z : Nat) : facePrefix z 0=∅ := by
  simp [facePrefix]

theorem face_net (hp : 0<p) (hq : 0<q) (hz : 0<z) (n : Nat) :
    faceRatio p q z n*faceDebits p q z n=Q q z*faceCredits p q z n := by
  induction n with
  | zero =>
    simp [faceDebits,faceCredits,faceRatio,faceBase,faceTop,faceBefore,faceAfter,
      faceOld,faceNext,face_empty,Q]
  | succ i ih =>
    by_cases hi : CornerIndex z i
    · have hh : i∉facePrefix z i := fun he=>Nat.lt_irrefl _ ((face_mem hz).mp he).2
      have hl : faceDebits p q z (i+1)=faceDebit p q z i*faceDebits p q z i := by
        rw [faceDebits,face_prefix_step hz hi,Finset.prod_insert hh];rfl
      have hr : faceCredits p q z (i+1)=faceCredit p q z i*faceCredits p q z i := by
        rw [faceCredits,face_prefix_step hz hi,Finset.prod_insert hh];rfl
      rw [hl,hr,←Nat.mul_assoc,face_rate hp hq hz hi,Nat.mul_right_comm,ih]
      ac_rfl
    unfold faceRatio faceBase faceTop faceBefore faceAfter faceDebits faceCredits
    rw [face_prefix_skip hz hi]
    exact ih

theorem face_debits_pos (hp : 0<p) (hz : 0<z) : 0<faceDebits p q z n :=
  Finset.prod_pos fun _ hi=>face_debit_pos hp ((face_mem hz).mp hi).1.1

theorem face_credits_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) : 0<faceCredits p q z n :=
  Finset.prod_pos fun _ hi=>face_credit_pos hp hq ((face_mem hz).mp hi).1.1

end A211384Rounding
#print axioms A211384Rounding.face_empty
#print axioms A211384Rounding.face_net
#print axioms A211384Rounding.face_debits_pos
#print axioms A211384Rounding.face_credits_pos
