import A211384ShortNinth
import A211384TriFiveBelow
import A211384TenthSample

/-!
# An absolute lower bound at ten and exclusion of an exact reset at 25q
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384Tri
variable {m q n : ℕ}

theorem ten_eighty (hm : 200 ≤ m) : 80*a m < a (10*m) := by
  by_cases h : m≤2^128
  · have h₀ := forty_three hm h
    have h₁ := double_le (show 0 < 4*m by omega)
    have h₂ := increasing (show 2*(4*m)<10*m by omega)
    omega
  by_contra! hh
  obtain ⟨t,hp,hl,ht,hs⟩ := A211384Tenth.sample (d:=9) (by decide) (by decide)
    ((show 2^127≤2^128 by decide).trans (le_of_not_ge h)) (by omega) hh
  have h₁ := Nat.mul_le_mul_right (a t) (grid_eighty t ⟨(le_of_not_ge h).trans hl.le,hp,hs⟩)
  rw [←mult_eq] at h₁
  have := increasing hl
  have := increasing ht
  omega

theorem five_large (hd : 8≤5*m) (hv : mult 2 (5*m)=2) :
    41 ≤ mult 5 m := by
  have h₁ := low_double (by omega) hv
  have h₂ := ten_eighty (by omega : 200 ≤ m)
  rw [show 10*m=2*(5*m) by omega,mult_eq 2 (5*m),hv,mult_eq 5 m,←mul_assoc] at h₂
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

theorem no_five_reset (hq : q.Prime) (hv : mult 2 (25*q)=2)
    (ha : a (25*q)=M (25*q)) : False := by
  have := hq.two_le
  have hc : Cut 5 2 (5^1*q) 1 2 31 :=
    Cut.at_power (t:=0) (by decide) hq (by decide +kernel)
  rw [show 25*q=5*(5^1*q) by omega] at hv ha
  have h₁ := five_large (by omega) hv
  have h₂ := hc.dvd (by decide) (by omega) (by omega) (by decide) (by decide)
    (by simpa using ha) hv
  have := Nat.le_of_dvd (by decide : 0<1*31) h₂
  omega

theorem five_double_reset (hq : q.Prime) (hv : mult 2 (25*q)=2)
    (hw : 2 < mult 2 (25*q-1)) :
    a (25*q)=62*a (5*q) ∧ mult 2 (25*q-1)=3 ∧
      (mult 2 (5*q)=2 ∨ mult 2 (5*q)=4) ∧
      31*a (5*q) ≤ a (25*q-1) ∧ 3*a (25*q-1)<124*a (5*q) := by
  have hq' := hq.two_le
  obtain ⟨hM,_,_,h⟩ := five_below hq hv hw
  have hb : mult 2 (5*q)=2 ∨ mult 2 (5*q)=4 := by
    rcases h with ⟨t,_,ht,_,he,_⟩|⟨_,_,he,_⟩
    · exact .inl (he _ ht.le le_rfl).1
    exact .inr he
  obtain ⟨ha,h₂,h₃,h₄⟩ := (sharp_drop (by omega) hv hw).2.resolve_left
    (no_five_reset hq hv)
  exact ⟨by omega,h₂,hb,by omega,by omega⟩

end A211384Short
#print axioms A211384Short.ten_eighty
#print axioms A211384Short.five_large
#print axioms A211384Short.no_five_reset
#print axioms A211384Short.five_double_reset
