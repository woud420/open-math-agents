import A211384ShortSevenMiddle
import A211384ShortSevenFirst

/-!
# The incompatible steady prime above five halves
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m : ℕ}

theorem seven_second (hm : 2^128 ≤ m) (he : ¬Earlier (14*m))
    (h₃ : a (3*m) ≤ 8*a m) (h₅ : 48*a m ≤ a (5*m)) (h₁₀ : a (10*m)=300*a m)
    (ht : a (12*m)=320*a m) (hu : a (14*m)=400*a m) : False := by
  have hx : a (12*m) ≤ 400*a (5*m/2) := by
    have := increasing (show m<5*m/2 by omega)
    omega
  obtain ⟨v,hp,_,hl,hv,hs⟩ := A211384AP.Ninth.sample (d:=4) (by decide) (by decide)
    (by omega) (by omega) hx
  have g : Grid v 4 := ⟨by omega,hp,hs⟩
  have h₁ := two_ninth (m:=m) (n:=v) (by omega) (by omega) (by omega) he
  have h₂ := increasing (show v<3*m by omega)
  have h₆ := two_ninth (m:=6*m) (n:=14*m) (by omega) (by omega) le_rfl he
  have h₇ := increasing (show 5*m<2*v by omega)
  have h₈ := increasing (show 2*v<6*m by omega)
  have h₉ := prime_multiple hp (by omega)
  have hd : mult 2 v=9 := by
    have ha : 6< mult 2 v := by
      by_contra! h
      have hy := Nat.mul_le_mul_right (a v) h
      rw [←mult_eq] at hy
      omega
    have hb : mult 2 v<12 := by
      by_contra! h
      have hy := Nat.mul_le_mul_right (a v) h
      rw [←mult_eq] at hy
      omega
    omega
  have hd' := g.transfer (by decide : 2∣4)
  rw [hd] at hd'
  have hd'' := g.dvd (by decide)
  rw [show a 4=6 by decide] at hd''
  have hh : 18∣mult 4 v := Nat.lcm_dvd hd' hd''
  have h₁₁ := increasing (show 10*m<4*v by omega)
  have h₁₂ := increasing hv
  have ha : 36< mult 4 v := by
    by_contra! h
    have hy := Nat.mul_le_mul_right (a v) h
    rw [←mult_eq] at hy
    omega
  have hb : mult 4 v<54 := by
    by_contra! h
    have hy := Nat.mul_le_mul_right (a v) h
    rw [←mult_eq] at hy
    omega
  omega

end A211384Short
#print axioms A211384Short.seven_second
