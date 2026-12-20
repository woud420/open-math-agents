import A211384Track22FiniteReturnTieOverlap

/-!
# The combined divisibility demand at the left endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The part of the binary quotient supported away from the consecutive terms. -/
def returnTieResidual (q z : Nat) := residual
  (Q 2 z*Nat.gcd (a z) (a (z-1))) (a (q-1)*a q)

def returnTieBill (q z : Nat) := Nat.lcm (returnTieResidual q z)
  (Nat.gcd (Q 2 q) (Q z (q-1)))

theorem Peak.return_tie_bill (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1)) :
    Nat.gcd (a (2*z)) (a (z-1)) ∣ a (q-1)*a q ∧
    returnTieBill q z ∣ Q 2 (q*(z-1)) := by
  obtain ⟨_,hu,_,_⟩ := h.return_tie_unit hz hb hs hf he hq hj
  have hh := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).1
  have hp := h.pair.right.large
  have hq' : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  have ho := odd_prime_not_even h.pair.right (by omega)
  have hd : a (2*z)∣a (z*(q-1)) := by
    rw [Nat.mul_comm z]
    exact divides (Nat.mul_dvd_mul_right (by omega : 2∣q-1) z)
  refine ⟨return_tie_split hu hd (divides (Nat.dvd_mul_right ..)),Nat.lcm_dvd ?_
    (return_tie_propagate hp (by omega) hu (dvd_refl (z-1)) (by decide : 0<2))⟩
  have ht := return_tie_scaled hu hd (show a (2*(z-1))∣a (2*(q*(z-1))) from
    divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))) (dvd_refl _) (by omega) hp
  rw [←quot 2 z,←quot 2 (z-1),hh,Nat.gcd_mul_left] at ht
  exact (residual_spec (Nat.mul_pos (q_pos (by decide : 0<2) (by omega : 0<z))
    (Nat.gcd_pos_of_pos_left _ (positive (by omega : 0<z))))).mpr ht

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_bill
