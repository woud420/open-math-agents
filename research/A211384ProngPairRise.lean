import A211384ProngPairCases

/-!
# The endpoint factor eliminates the ninefold case for h≥2
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem drop_pred {a b : ℕ} (hd : a+1∣b*a) : a+1∣b := by
  have h := Nat.dvd_sub (dvd_mul_left (a+1) b) hd
  rwa [mul_add b a,mul_one,Nat.add_sub_cancel_left] at h

theorem no_nine {m z h F K L d : ℕ}
    (hh : 2≤h) (hz : 0<z) (hf : 20*h≤F) (ha : z*m^2≤9*h)
    (hk : K=9*(F+1)) (hl : L=9*F+3)
    (hd : d=m*F+h) (hP : L*(F+1)∣d*(K*F)) : False := by
  have hm : m<3*h := by
    have h₀ := (Nat.le_mul_of_pos_left (m^2) hz).trans ha
    by_contra! hn
    have h₁ := Nat.pow_le_pow_left hn 2
    nlinarith only [h₀,h₁,hh,Nat.mul_le_mul_left h hh]
  rw [hk,hl,show (9*F+3)*(F+1)=(3*F+1)*(3*(F+1)) by ring,
    show d*(9*(F+1)*F)=d*(3*F)*(3*(F+1)) by ring] at hP
  have h₀ := drop_pred (Nat.dvd_of_mul_dvd_mul_right (by omega : 0<3*(F+1)) hP)
  have h₁ := Nat.dvd_sub (dvd_mul_of_dvd_right h₀ 3) (dvd_mul_left (3*F+1) m)
  rw [show 3*d-m*(3*F+1)=3*h-m by
    rw [hd,mul_add,mul_add m,mul_one,show 3*(m*F)=m*(3*F) by ring];omega] at h₁
  have h₂ := Nat.le_of_dvd (show 0<3*h-m by omega) h₁
  omega

#print axioms no_nine
end A211384Prong
