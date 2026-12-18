import A211384Track20FirstAsym

/-!
# Recovery using any earlier multiple of the base predecessor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem First.window (h : First p q z) (hi : i<p*z) (hm : 0< m)
    (ht : 1<t) (he : i=m*t) (ho : ¬2∣q ∨ ¬2∣m)
    (hs : a (p*z)≤a i+lost p q z*a z) :
    mult q t< mult q z := by
  have h₁ : q*i<p*q*z := by rw [mul_comm p q,mul_assoc];exact Nat.mul_lt_mul_of_pos_left hi h.hq.pos
  have h₂ : mult q t≤ mult q i := by
    rw [he,←mul_assoc q m] at h₁
    rw [he]
    exact mono_product h.prior h.hq.pos ht hm ho h₁
  have h₃ : mult p (q*z)*a z≤a i := by
    rw [mult_eq p z,lost,Nat.sub_mul] at hs
    have := Nat.mul_le_mul_right (a z) h.hd.le
    omega
  have h₄ := increasing h₁
  have h₅ : a (p*q*z)=mult q z*(mult p (q*z)*a z) := by
    rw [mul_assoc p q,mult_eq p (q*z),mult_eq q z,mul_left_comm]
  rw [h₅,mult_eq q i] at h₄
  exact h₂.trans_lt (Nat.lt_of_mul_lt_mul_right (h₄.trans_le (Nat.mul_le_mul_left _ h₃)))

theorem First.window_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hi : i<p*z) (hm : 0< m) (he : i=m*(z-1)) (ho : ¬2∣q ∨ ¬2∣m)
    (hs : mult p (q*z)*a z≤a i)
    (hw : block q z (z-1)<a (z-1)+2*mult q z) :
    Bad z ∧ Earlier (p*q*z) := by
  have h₀ := h.window hi hm (by omega : 1<z-1) he ho (by
    rw [mult_eq p z,lost,Nat.sub_mul];omega)
  have h₁ := (step_charge (by omega) h₀).trans_lt hw
  rw [mul_comm 2] at h₁
  have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left h₁)
  have := increasing (show z-1<z by omega)
  have hb : Bad z := ⟨by omega,hc,by omega,by omega,by omega⟩
  have h₃ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₃ (show 0<z by omega),hb⟩

end A211384Track20
#print axioms A211384Track20.First.window
#print axioms A211384Track20.First.window_descent
