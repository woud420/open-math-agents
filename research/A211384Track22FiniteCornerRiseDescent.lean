import A211384Track22FiniteCornerRiseTrim

/-!
# A descent test comparing earlier numerator and denominator least common multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rise_remainder_dvd (p q z : Nat) :
    riseRemainder p q z∣riseMix p q z := by
  apply Finset.lcm_mono_fun
  rintro ⟨i,j⟩ _
  exact Nat.gcd_dvd_left ..

theorem rise_remainder_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<riseRemainder p q z := Nat.pos_of_dvd_of_pos (rise_remainder_dvd p q z)
      (rise_mix_pos hp hq hz)

theorem rise_z_pos (hp : 0<p) (hz : 0<z) : 0<riseZ p q z := by
  have hv : 0<∏ i∈primeRows z, lossDiv p q i :=
    Finset.prod_pos fun i hi=>loss_pos hp ((prime_rows_iff hz).mp hi).1.1
  exact Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem _ hi) hv

def RisePressure (p q z : Nat) :=
  slots p q z * riseFloor p q z (primeRows z) < riseRemainder p q z * riseZ p q z

theorem Peak.rise_pressure (h : Peak p q z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) : RisePressure p q z := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz := Nat.zero_lt_of_lt h.base
  have hh : riseFloor p q z (primeRows z)∣cornerNum p q z :=
    rise_floor_dvd hp' hq' hz fun i hi=>((prime_rows_iff hz).mp hi).1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd (corner_num_pos hz) hh))
    (Nat.lt_of_lt_of_le (corner_num_slots hp.large hq.large hz).1
      (Nat.le_of_dvd (Nat.mul_pos (rise_remainder_pos hp' hq' hz) (rise_z_pos hp' hz))
        (rise_trim_cover hp hq h.base ha hb)))

theorem Peak.rise_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hn : ¬RisePressure p q z) : FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  exact hn (h.rise_pressure ha hb)

end A211384Rounding
#print axioms A211384Rounding.rise_remainder_pos
#print axioms A211384Rounding.Peak.rise_pressure
#print axioms A211384Rounding.Peak.rise_descent
