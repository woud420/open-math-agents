import A211384Track22FiniteCofaceBalance

/-!
# A necessary excess at the same earlier divisor on the two rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_balance_slots (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    slots p q z*faceCredits p q z z<faceDebits p q z z ∧
    faceDebits p q z z≤(slots p q z+1)*faceCredits p q z z := by
  have hz' := Nat.zero_lt_of_lt hz
  have h₁ := coface_price hp.large hq.large hz'
  have h₂ := face_balance hp hq hz he ha hb
  have hk := pitch_pos hq.large (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hz')
  have hc := face_credits_pos (p:=p) (q:=q) (n:=z)
    (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz'
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=K q (p*z))
    rw [h₂,←Nat.mul_assoc,Nat.mul_comm (K ..)]
    exact Nat.mul_lt_mul_of_pos_right h₁.1 hc
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [h₂,←Nat.mul_assoc (K ..),Nat.mul_comm (K ..)]
  exact Nat.mul_le_mul_right _ h₁.2

theorem face_greedy_cut (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (h : Q q (p*z)<Q q z) :
    ∃ i, CornerIndex z i ∧ faceCredit p q z i<faceDebit p q z i ∧
      faceDebit p q z i∣multiplier (p*i) ∧ faceCredit p q z i∣multiplier (q*p*i) := by
  have hz' := Nat.zero_lt_of_lt hz
  have ht := (face_equiv hp hq hz he ha hb).mp h
  have hw := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos
    (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large)) hz')
  by_contra! hn
  apply Nat.not_lt_of_ge _ ht
  apply le_trans _ (Nat.le_mul_of_pos_left _ hw)
  apply Finset.prod_le_prod'
  intro i hi
  have hv := ((face_mem hz').mp hi).1
  exact Nat.le_of_not_lt fun hh=>hn i hv hh (face_debit_charge hp hz' hv)
    (face_credit_charge hp hq hz' hv)

end A211384Rounding
#print axioms A211384Rounding.face_balance_slots
#print axioms A211384Rounding.face_greedy_cut
