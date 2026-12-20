import A211384Track22FiniteReturnAll
import A211384Track22WidePower
import A211384Track22FiniteHalfLoss
import A211384Track22FiniteCornerEscape

/-!
# Removing all prime-power side quotients from large losses at a widest peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Widest.return_power (hw : Widest p q z) (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hi : p≤q) (hu : hasPower (Q p z))
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    6*Q p z≤a (z-1) := by
  obtain ⟨r,x,hr,hn,hl,hx,rfl,he,_⟩ := hw.attained h
    (fun hh=>hc (prime_iff.mp hh)) hu (h.step_resets (by omega) (by omega) hs hf).2.1
  have hn' : ¬IsPrime x := fun ht=>h.step_loss (by omega) hr ht (by omega) hs hf
  have h₂ : x≠2 := fun h₂=>hn' (by rw [h₂];exact twoPrime)
  have h₃ : x≠3 := fun h₃=>hn' (by rw [h₃];exact threePrime)
  have hv := Nat.mul_lt_mul_of_pos_right (by omega : p<r) (by omega : 0<x)
  rw [←he,Nat.mul_comm]
  apply le_trans (Nat.mul_le_mul_left _ (show 6≤a x by
    rw [←show a 4=6 by decide];exact term_mono (by omega)))
  rw [quot]
  exact term_mono (by omega)

theorem Widest.return_power_descent (hw : Widest p q z) (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hi : p≤q) (hu : hasPower (Q p z))
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<6*(slots p q z+1) ∨
      (a z≤8*(a (z-1)-1) ∧ Q p z≠2*Q p (q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hv := hw.return_power h hz hc hi hu hs hf
  rcases hh with hh|⟨ha,he⟩
  · have := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
    omega
  have ht := (h.near_half hz hs hf).resolve_right (Nat.not_lt_of_ge ha)
  have := step_base_size (by omega : 26≤z)
  have := Nat.div_le_self (Q p z) (Nat.gcd (Q p z) (Q p (q*z)))
  exact he (ht.exact (b:=3) (by omega) (by unfold residual;omega))

end A211384Rounding
#print axioms A211384Rounding.Widest.return_power
#print axioms A211384Rounding.Widest.return_power_descent
