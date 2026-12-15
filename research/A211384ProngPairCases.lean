import A211384ProngPairClass

/-!
# The exceptional linear equations after the quadratic bound
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem beta_linear {m z h F K : ℕ}
    (hh : 2≤h) (hm : 0< m) (hz : 0<z)
    (hk : h*K=z*m^2*F+z*m*h+2*m)
    (ha : z*m^2≤9*h)
    (hcase : h=m ∨ z*h+2=z*m) :
    (∃ α, 2≤α ∧ K=α*(F+1)+2) ∨ K=8*(F+1) ∨ K=9*(F+1) ∨ 3*K=25*(F+1) := by
  rcases hcase with h₀|h₀
  · left
    subst h
    exact ⟨z*m,hh.trans (Nat.le_mul_of_pos_left _ hz),
      Nat.eq_of_mul_eq_mul_left hm (by nlinarith only [hk])⟩
  right
  have h₁ : h< m := Nat.lt_of_mul_lt_mul_left (show z*h<z*m by omega)
  have h₂ : z≤2 := by
    have := Nat.mul_le_mul_left z (show h+1≤ m by omega)
    rw [mul_add,mul_one] at this
    omega
  interval_cases z
  · have h₃ : m=h+2 := by omega
    have h₄ : h≤4 := by
      rw [h₃] at ha
      by_contra! hn
      nlinarith only [ha,hn,Nat.mul_le_mul_left h (show 5≤h by omega)]
    interval_cases h <;> norm_num at h₃ <;> subst m <;> norm_num at hk ⊢ <;> omega
  have h₃ : m=h+1 := by omega
  have h₄ : h≤2 := by
    rw [h₃] at ha
    by_contra! hn
    nlinarith only [ha,hn,Nat.mul_le_mul_left h (show 3≤h by omega)]
  rw [show h=2 by omega,show m=3 by omega] at hk
  norm_num at hk;omega

theorem no_twenty_five {F K L D : ℕ} (hf : 32≤F)
    (hd : 2≤D) (hd' : D≤3*(F+1))
    (he : L*(F+1)=K*F+1+D)
    (ht : L*(F+1)∣D^2-1)
    (hk : 3*K=25*(F+1)) : False := by
  have h₀ := Nat.le_of_dvd (show 0<D^2-1 by have := Nat.pow_le_pow_left hd 2;omega) ht
  have h₁ : 8*(F+1)<3*(D+1) := by
    by_contra! h
    have h₂ := Nat.pow_le_pow_left h 2
    have h₃ := congrArg (fun x => F*x) hk
    have h₄ : L*(F+1)≤D^2 := by omega
    nlinarith only [hf,h₃,h₂,he,h₄,hd,Nat.mul_le_mul_left F hf]
  have h₂ : F+1∣3*(D+1) := by
    have h₃ := Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left (F+1) L) 3)
      (dvd_mul_left (F+1) (25*F))
    have h₄ := congrArg (fun x => F*x) hk
    rwa [show 3*(L*(F+1))-25*F*(F+1)=3*(D+1) by
      exact Nat.sub_eq_of_eq_add (by nlinarith only [h₄,he])] at h₃
  obtain ⟨r,hr⟩ := h₂
  have h₃ : 8<r := Nat.lt_of_mul_lt_mul_left
    (show (F+1)*8<(F+1)*r by rw [mul_comm (F+1) 8];omega)
  have h₄ : r<10 := Nat.lt_of_mul_lt_mul_left
    (show (F+1)*r<(F+1)*10 by omega)
  rw [show r=9 by omega] at hr
  have h₅ : D=3*F+2 := by omega
  have h₆ : D^2-1=(9*F+3)*(F+1) := by
    rw [h₅,show (3*F+2)^2=(9*F+3)*(F+1)+1 by ring,Nat.add_sub_cancel]
  rw [h₆] at ht
  have h₇ := Nat.dvd_of_mul_dvd_mul_right (by omega : 0<F+1) ht
  have h₈ : 3*L=25*F+9 := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<F+1)
    have h₉ := congrArg (fun x => F*x) hk
    nlinarith only [h₉,he,h₅]
  have h₉ := Nat.le_of_dvd (show 0<9*F+3-L by omega) (Nat.dvd_sub h₇ dvd_rfl)
  omega

#print axioms beta_linear
#print axioms no_twenty_five
end A211384Prong
