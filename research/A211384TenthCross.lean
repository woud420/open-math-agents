import A211384TenthCompare

/-!
# Forcing sixteen and eighteen without the exact-jump hypothesis
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global

variable {s d q : ℕ}

theorem five_twenty (hs : 2^128<s) (hj : 5*a (5*s-1)<124*a s)
    (hf : a (5*s)=31*a s)
    (h₃ : a (3*s)=20*a s) (h₄ : a (4*s)=24*a s) : False := by
  norm_num at hs
  have h₁ := increasing.monotone (show s≤9*s/8 by omega)
  have h₂ := increasing.monotone (show s≤3*s/2 by omega)
  obtain ⟨t,hp,ht,ht',hQ⟩ := A211384Tenth.sample (m:=9*s/8) (n:=5*s) (d:=4) (H:=31)
    (by decide) (by decide) (by norm_num;omega) (by omega) (by omega)
  obtain ⟨u,hr,hu,hu',hR⟩ := A211384Tenth.sample (m:=3*s/2) (n:=5*s) (d:=3) (H:=31)
    (by decide) (by decide) (by norm_num;omega) (by omega) (by omega)
  have ha := increasing (show 3*s<2*u by omega)
  have hb := increasing (show 4*s<3*u by omega)
  have hc := increasing.monotone (show 4*t≤5*s-1 by omega)
  have hd := increasing.monotone (show 3*u≤5*s-1 by omega)
  exact five_pair_order (by omega : s<t) (by omega : t<u) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (by simpa only [show a 3=4 by decide] using
      scale_constant_dvd (by omega) hp (hQ 3 (by decide) (by decide)))
    (by simpa only [show a 4=6 by decide] using
      scale_constant_dvd (by omega) hp (hQ 4 (by decide) le_rfl))
    (by simpa only [show a 2=3 by decide] using
      scale_constant_dvd (by omega) hr (hR 2 (by decide) (by decide)))
    (by simpa only [show a 3=4 by decide] using
      scale_constant_dvd (by omega) hr (hR 3 (by decide) le_rfl))

theorem five_twenty_four (hs : 2^128<s) (hj : 5*a (5*s-1)<124*a s)
    (hf : a (5*s)=31*a s) (h : 2*d-1=5*s) (he : 2*a d=31*a s+1)
    (h₃ : a (3*s)=16*a s) (h₄ : a (4*s)=24*a s) : False := by
  norm_num at hs
  have h₁ := increasing.monotone (show s≤4*s/3 by omega)
  have h₂ := increasing (show 9*s/2<5*s by omega)
  obtain ⟨u,hr,hu,hu',hR⟩ := A211384Tenth.sample (m:=4*s/3) (n:=9*s/2) (d:=3) (H:=31)
    (by decide) (by decide) (by norm_num;omega) (by omega) (by omega)
  have ha := increasing (show 2*u<3*s by omega)
  have hb := increasing (show 4*s<3*u by omega)
  have hc := increasing (show d<2*u by omega)
  have hd := increasing.monotone (show 3*u≤5*s-1 by omega)
  have hw := scale_constant_dvd (by omega) hr (hR 2 (by decide) (by decide))
  have hv := scale_constant_dvd (by omega) hr (hR 3 (by decide) le_rfl)
  rw [show a 2=3 by decide] at hw
  rw [show a 3=4 by decide] at hv
  have hx := increasing (show s<u by omega)
  have h₅ := Nat.lt_of_mul_lt_mul_right (show mult 2 u*a u<16*a u by rw [←mult_eq];omega)
  have h₆ := Nat.lt_of_mul_lt_mul_right (show 3*mult 2 u*a u<2*mult 3 u*a u by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  have h₇ := Nat.lt_of_mul_lt_mul_right (show 5*mult 3 u*a u<8*mult 2 u*a u by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  clear * - hw hv h₅ h₆ h₇
  have : mult 2 u=0 ∨ mult 2 u=3 ∨ mult 2 u=6 ∨ mult 2 u=9 ∨ mult 2 u=12 ∨ mult 2 u=15 := by omega
  rcases this with e|e|e|e|e|e <;> omega

end A211384Edge
#print axioms A211384Edge.five_twenty
#print axioms A211384Edge.five_twenty_four
