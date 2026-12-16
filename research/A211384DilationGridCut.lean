import A211384DilationGridPower

/-!
# Growth forces large multipliers at a reset across every large divisor
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384Prong A211384Edge

variable {m h b R j : ℕ}

theorem drop_power_floor (hm : 0 < m)
    (hd : 200 ≤ (2*h/19^j)*m) (hv : mult 2 (h*m)=2) :
    217^j*(2*h/19^j) ≤ 2*mult h m := by
  have h₀ := Nat.mul_le_mul_right m (Nat.mul_div_le (2*h) (19^j))
  rw [mul_assoc 2,mul_assoc] at h₀
  have h₁ := nineteen_stretch hd h₀
  have h₂ := Nat.mul_le_mul_right (a m) (mult_lower hm (2*h/19^j))
  rw [←mult_eq] at h₂
  have h₃ := (Nat.mul_le_mul_left _ h₂).trans h₁
  rw [mult_eq 2 (h*m),hv,mult_eq h m,←mul_assoc,←mul_assoc] at h₃
  exact Nat.le_of_mul_le_mul_right h₃ (pos _ hm)

theorem drop_scale_six (hh : 10 ≤ h) (hd : 8≤h*m) (hv : mult 2 (h*m)=2) :
    6*h < mult h m := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < h*m)
  have h₀ := low_double (by omega) hv
  have h₁ : h ≤ 19*(2*h/19) := by omega
  have h₂ := Nat.mul_le_mul_right m h₁
  rw [mul_assoc] at h₂
  have := drop_power_floor (j:=1) hm (by simp;omega) hv
  simp at this
  have h₃ : 1 ≤ 2*h/19 := by omega
  by_cases h' : 19 ≤ h <;> omega

theorem drop_scale_small (hh : 3 ≤ h) (hd : 8≤h*m) (hv : mult 2 (h*m)=2) :
    3*h < mult h m := by
  by_cases hl : 10 ≤ h
  · have := drop_scale_six hl hd hv
    omega
  have h₀ := low_double (by omega) hv
  have h₁ := Nat.mul_le_mul_right m (show h ≤ 9 by omega)
  have hm : 200 ≤ m := by omega
  have ht : 0 < m := by omega
  have h₂ : 6*h*a m < a (2*(h*m)) := by
    have h₃ := Nat.mul_le_mul_right m hh
    by_cases hs : h=3
    · rw [hs,show 2*(3*m)=6*m by omega]
      have := pos m ht
      have := six_global hm
      omega
    by_cases hs' : h=4
    · rw [hs',show 2*(4*m)=8*m by omega]
      exact global_stable grid_6 (by decide) (by decide) hm (by decide) (by omega)
    have h₄ := Nat.mul_le_mul_right m (show 5 ≤ h by omega)
    by_cases hs'' : h≤6
    · have hz := Nat.mul_le_mul_right (a m) (show 6*h≤36 by omega)
      exact (hz.trans_lt (global_ten hm)).trans_le (increasing.monotone (by omega))
    have h₅ := Nat.mul_le_mul_right m (show 7 ≤ h by omega)
    by_cases hs''' : h=7
    · rw [hs''',show 2*(7*m)=14*m by omega]
      have := global_fourteen hm
      omega
    by_cases hs₄ : h=8
    · rw [hs₄,show 2*(8*m)=16*m by omega]
      have := global_stable grid_13 (by decide) (by decide) hm (by decide)
        (by omega : 47*13*m≤40*(16*m))
      omega
    rw [show h=9 by omega,show 2*(9*m)=18*m by omega]
    have := global_17 hm
    have := increasing (show 17*m<18*m by omega)
    omega
  rw [mult_eq 2 (h*m),hv,mult_eq h m,←mul_assoc 2] at h₂
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

end A211384Global
#print axioms A211384Global.drop_power_floor
#print axioms A211384Global.drop_scale_six
#print axioms A211384Global.drop_scale_small
