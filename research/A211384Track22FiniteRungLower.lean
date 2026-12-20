import A211384Track22OriginRungProduct
import A211384Track22OriginRung
import A211384Track22FiniteScaleDescent

/-!
# Simultaneous lower bounds independent of the multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_fifth (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hp : 3≤p) :
    a (z-1)^5<1296*a (p*z) := by
  have ht := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ht
  have hu := Nat.le_trans (h.interp_half (by omega) hp)
    (Nat.mul_le_mul (Nat.le_of_lt h.loss) (term_mono (show (z+1)/2≤z-1 by omega)))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [←Nat.pow_succ,show Nat.succ 5=3+3 by decide,Nat.pow_add]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ht ht)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
  rw [←quot p z,show 1296=36*36 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem Peak.rung_third (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)^3<2*a (p*z) := by
  have ht := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ht
  have hv := slot_gcd h
  rw [Nat.pow_succ',←quot p z,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_lt (by omega) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_fifth
#print axioms A211384Rounding.Peak.rung_third
