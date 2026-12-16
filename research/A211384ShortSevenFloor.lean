import A211384ShortSevenModulus

/-!
# A uniform factor of two hundred at scale forty thirds
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {n m q : ℕ}

/-- No large upper cutoff appears in this bound. -/
theorem fourteen_floor (hm : 600 ≤ m) (hn : 40*m≤3*n)
    (he : ¬Earlier n) : 200*a m < a n := by
  by_cases h : m ≤ 2^128
  · have := A211384Universal.Budget.effective (m:=m) (z:=n) hm h (by omega)
    omega
  by_contra! ha
  obtain ⟨t,hp,hl,hu,hr,hs⟩ := avoids_sample (m:=m) (n:=n) (d:=12) (H:=200)
    (by decide) (by decide) (by norm_num at h ⊢;omega) (by omega) ha
  have g : Grid t 12 := ⟨(le_of_not_ge h).trans hl.le,hp,hs⟩
  have he' : ¬Earlier (12*t) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  have hx := increasing hl
  have hy := increasing hu
  have hq := Nat.lt_of_mul_lt_mul_right (show mult 12 t*a t < 200*a t by
    rw [←mult_eq];omega)
  exact hr (seven_modulus g he' hq.le)

theorem seven_floor (hd : 8 ≤ 7*m) (hv : mult 2 (7*m)=2) (he : ¬Earlier (14*m)) :
    100 < mult 7 m := by
  have h := low_double (by omega) hv
  have h₁ := fourteen_floor (m:=m) (n:=14*m) (by omega) (by omega) he
  rw [show 14*m=2*(7*m) by omega,mult_eq 2 (7*m),hv,mult_eq 7 m,←mul_assoc] at h₁
  have := Nat.lt_of_mul_lt_mul_right h₁
  omega

end A211384Short
#print axioms A211384Short.fourteen_floor
#print axioms A211384Short.seven_floor
