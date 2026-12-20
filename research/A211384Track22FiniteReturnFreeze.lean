import A211384Track22FiniteReturnFar
import A211384Track22FiniteReturnWindow

/-!
# An attaining cofactor lies beyond the initial 69 terms, without a slot restriction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_freeze (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hx : 0<x) (hd : x∣q*z) (he : Q p z≤Q p x) :
    70≤x := by
  apply Nat.le_of_not_lt
  intro hl
  exact Nat.not_lt_of_ge he (h.return_separate
    (return_initial hz (h.step_strict (by omega) (by omega) hs hf)) hx hl hd)

theorem Peak.return_frozen (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hu : hasPower (Q p z)) :
    ∃ r x, IsPrime r ∧ r≠p ∧ 70≤x ∧ z=r*x ∧ Q p x=Q p z ∧ Peak p r (q*x) := by
  obtain ⟨r,x,hr,hn,hx,hh,he,_,_,_,ht⟩ := h.attain (fun hp=>hc (prime_iff.mp hp)) hu
    (h.step_resets (by omega) (by omega) hs hf).2.1
  have hd : x∣q*z := by rw [hh,←Nat.mul_assoc];exact Nat.dvd_mul_left ..
  exact ⟨r,x,hr,hn,h.return_freeze hz hs hf (by omega) hd he.ge,hh,he,ht⟩

theorem Widest.return_frozen (hw : Widest p q z) (h : Peak p q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hi : p≤q) (hu : hasPower (Q p z))
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    70*q≤z ∧ a 70*Q p z≤a (z-1) := by
  obtain ⟨r,x,hr,hn,hx,hz',he,ht⟩ := h.return_frozen hz hc hs hf hu
  have hl := hw p r (q*x) ht (by rw [hz'];ac_rfl)
  rw [hz'] at hl
  have hh := Nat.le_of_mul_le_mul_right hl (by omega : 0<x)
  have hv := Nat.mul_lt_mul_of_pos_right (by omega : p<r) (by omega : 0<x)
  constructor
  · rw [hz',Nat.mul_comm 70];exact Nat.mul_le_mul hh hx
  rw [←he,Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hx))
  rw [quot]
  exact term_mono (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_freeze
#print axioms A211384Rounding.Peak.return_frozen
#print axioms A211384Rounding.Widest.return_frozen
