import A211384Track22FiniteJointLossMildResetLine

/-!
# The complete payment for a first deletion that resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_reset_bound (h : Prior n) (hn : 35*x≤n) (hx : 100≤x)
    (he : (5*(7*x)).primeFactors={5,7,11,13,17,19}) (hq : 41≤q) (hq' : q≤47)
    (hm : a (5*(7*x))=modulus (5*(7*x))) (hl : a (5*(7*x)-1)^2<a (5*(7*x))) :
    JointResetPaid q x := by
  obtain ⟨hr,hs,hu,hv⟩ := joint_reset_rows he
  have hx' : 0<x := by clear * - hx;omega
  have hy : 5*(7*x)-1+1=5*(7*x) := by clear * - hx;omega
  have ht := joint_reset_five he (Nat.mul_pos (by decide) hx') hm
  rw [Nat.mul_div_cancel_left _ (by decide : 0<7),Nat.mul_div_assoc _ hr,
    Nat.mul_div_assoc _ hs,Nat.mul_div_assoc _ hu,Nat.mul_div_assoc _ hv] at ht
  have hh := le_trans (Nat.mul_le_mul_right _ hl.le) ht
  have h₀ {r : Nat} (hr : r∣x) : 1≤a (7*(x/r)) :=
    positive (Nat.mul_pos (by decide)
      (Nat.div_pos (Nat.le_of_dvd hx' hr) (Nat.pos_of_dvd_of_pos hr hx')))
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h₀ hr) (h₀ hs)) (h₀ hu)) (h₀ hv)
  have h₂ := Nat.mul_le_mul_left (a x) h₁
  simp only [Nat.mul_one] at h₂
  rw [←Nat.mul_assoc (a x),←Nat.mul_assoc (a x),←Nat.mul_assoc (a x)] at h₂
  have h₃ := le_trans (by decide +kernel : 1296≤a 53) (term_mono (by clear * - hx;omega : 53≤x))
  have h₄ := Nat.mul_div_cancel' hu
  have h₅ := Nat.mul_div_cancel' hv
  obtain ⟨ha,hb⟩ := h.joint_reset_line hn hx h₄ h₅ hq
  have h₆ := Nat.mul_le_mul_right (x/19) hq
  have h₇ := Nat.mul_le_mul_right (7*(x/17)) hq'
  have h₈ := Nat.mul_le_mul_right (7*(x/19)) hq'
  have hc : 5*(7*(x/11))≤q*(x/11) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) hq)
  have hd : 5*(7*(x/13))≤q*(x/13) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) hq)
  unfold JointResetPaid
  exact joint_reset_pay (lt_of_lt_of_le (positive hx') h₂) h₃ hh ha hb
    (term_mono hc) (term_mono hd)
    (term_mono (by linarith only [h₄,h₅,h₆,hx] : 5*(7*(x/17))≤q*(x/19)))
    (term_mono (by linarith only [h₄,h₇,hx,hy])) (term_mono (by linarith only [h₅,h₈,hx,hy])) h₂

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_reset_bound
