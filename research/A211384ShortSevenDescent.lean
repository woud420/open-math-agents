import A211384ShortSevenSecond

/-!
# Unconditional descent from a drop at forty-nine times a prime
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {q m : ℕ}

theorem seven_200 (hd : 7∣m) (h : 7 ≤ 7*m) (hp : (a m).Coprime 100)
    (hv : mult 2 (7*m)=2) (hl : a (7*m)=200*a m) : Earlier (14*m) := by
  by_contra he
  have h₀ := low_double h hv
  have hm : 2^128 ≤ m := by
    by_contra! h'
    have := A211384Universal.Budget.effective (m:=m) (z:=7*m) (by omega) h'.le (by omega)
    omega
  have hu : a (14*m)=400*a m := by
    rw [show 14*m=2*(7*m) by omega,mult_eq 2 (7*m),hv,hl]
    omega
  obtain ⟨ht,h₄,h₉⟩ := seven_twelve hm hd hp he hl hu
  obtain ⟨h₅,h₉'⟩ := seven_first hm he hl hu h₄ h₉ ht
  obtain ⟨h₃,h₅',h₁₀⟩ := seven_middle hm hd hp he h₅ h₉' ht
  exact seven_second hm he h₃ h₅' h₁₀ ht hu

theorem seven_descent (hq : q.Prime) (hv : mult 2 (49*q)=2)
    (hw : 2 < mult 2 (49*q-1)) : Earlier (98*q) := by
  by_contra he
  obtain ⟨_,hl,_,hp⟩ := seven_exact hq hv hw he
  have := hq.two_le
  rw [show 49*q=7*(7*q) by omega] at hv hl
  rw [show 98*q=14*(7*q) by omega] at he
  exact he (seven_200 (dvd_mul_right 7 q) (by omega) hp hv hl)

theorem seven_previous (hq : q.Prime) (hv : mult 2 (49*q)=2)
    (he : ¬Earlier (98*q)) : mult 2 (49*q-1)=2 := by
  have := hq.two_le
  have := mult_lower (by omega : 0<49*q-1) 2
  exact le_antisymm (le_of_not_gt (fun h => he (seven_descent hq hv h))) this

end A211384Short
#print axioms A211384Short.seven_200
#print axioms A211384Short.seven_descent
#print axioms A211384Short.seven_previous
