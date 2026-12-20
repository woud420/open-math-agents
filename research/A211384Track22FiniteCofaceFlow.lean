import A211384Track22FiniteCofaceTransition

/-!
# A charge at each of the two corresponding greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceDebit (p q z i : Nat) := Nat.gcd (faceInput p z i) (faceRatio p q z i)
def faceCredit (p q z i : Nat) :=
  residual (a (q*p*i)) (Nat.lcm (a (p*i)) (faceTop p q z i))

theorem face_credit_charge (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) : faceCredit p q z i∣multiplier (q*p*i) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have h₁ : a (q*i)∣faceTop p q z i :=
    Nat.dvd_mul_left_of_dvd (divides (Nat.mul_dvd_mul_left q hi.2.2)) _
  unfold faceCredit
  rw [Nat.mul_assoc q p]
  apply tie_fund_charge hq (Nat.mul_pos hp' hi.1) (Nat.dvd_lcm_left ..)
  intro j hj hl hd
  apply Nat.dvd_trans _ (Nat.dvd_lcm_right ..)
  by_cases he : p∣j
  · obtain ⟨k,rfl⟩ := he
    have hk := Nat.pos_of_mul_pos_left hj
    have hv := (face_after_spec hp' hq' hz).mp (Nat.dvd_refl (faceAfter p q z i)) k
      ⟨hk,Nat.lt_trans (Nat.lt_of_mul_lt_mul_left hl) hi.2.1,
        Nat.dvd_trans (Nat.dvd_of_mul_dvd_mul_left hp' hd) hi.2.2⟩
      (Nat.lt_of_mul_lt_mul_left hl)
    rw [Nat.mul_assoc q p] at hv
    exact hv
  have hv : j∣i := (hp.coprime_of_not_dvd he).symm.dvd_of_dvd_mul_left hd
  exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hv)) h₁

theorem face_debit_charge (hp : IsPrime p) (hz : 0<z) (hi : CornerIndex z i) :
    faceDebit p q z i∣multiplier (p*i) :=
  Nat.dvd_trans (Nat.gcd_dvd_left ..) (face_input_charge hp hz hi)

end A211384Rounding
#print axioms A211384Rounding.face_credit_charge
#print axioms A211384Rounding.face_debit_charge
