import A211384Track22FiniteCornerRiseDescent

/-!
# A test before computing either the final modulus or its multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RiseSmall (p q z : Nat) :=
  riseRemainder p q z * riseZ p q z ≤ riseFloor p q z (primeRows z)

theorem rise_prevents_drop (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) (hx : RiseSmall p q z) :
    Q p z≤Q p (q*z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hh : riseFloor p q z (primeRows z)∣cornerNum p q z :=
    rise_floor_dvd hp' hq' hz' fun i hi=>((prime_rows_iff hz').mp hi).1
  have hd := Nat.le_of_dvd (Nat.mul_pos (rise_remainder_pos hp' hq' hz') (rise_z_pos hp' hz'))
    (rise_trim_cover hp hq hz ha hb)
  have hu := Nat.le_trans hd (Nat.le_trans hx (Nat.le_of_dvd (corner_num_pos hz') hh))
  apply Nat.le_of_not_lt
  rw [corner_num_drop hp.large hq' hz']
  exact Nat.not_lt_of_ge (Nat.le_trans hu (Nat.le_mul_of_pos_left _
    (mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hq') hz'))))

theorem Peak.rise_small_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hx : RiseSmall p q z) : FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  exact Nat.not_le_of_gt h.loss (rise_prevents_drop h.pair.left h.pair.right h.base ha hb hx)

end A211384Rounding
#print axioms A211384Rounding.rise_prevents_drop
#print axioms A211384Rounding.Peak.rise_small_descent
