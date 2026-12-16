import A211384TenthCross

/-!
# A lower bound for the preceding term at the remaining pair
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global
variable {s t u d : ℕ}

theorem five_first_short (hs : 3≤ s)
    (h₂ : a (3*s)=16*a s) (h₃ : a (4*s)=18*a s)
    (h₅ : a (4*t)<24*a s)
    (hp : t.Prime) (ht : s<t) (ht' : 3*t<4*s)
    (hQ : ∀ k, 1≤k → k≤4 → mult k (t-1)=mult k t) :
    mult 3 t=16 ∧ mult 4 t=18 ∧ 4*a (4*t) < 81*a s := by
  have ha := increasing ht
  have hb := increasing ht'
  have hc := increasing (show 3*s<3*t by omega)
  have hd := increasing (show 3*t<4*t by omega)
  have h₆ := scale_constant_dvd (by omega) hp (hQ 3 (by decide) (by decide))
  have h₇ := scale_constant_dvd (by omega) hp (hQ 4 (by decide) le_rfl)
  rw [show a 3=4 by decide] at h₆
  rw [show a 4=6 by decide] at h₇
  have h8 := Nat.lt_of_mul_lt_mul_right (show 2*mult 4 t*a t<3*mult 3 t*a t by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  have h9 := Nat.lt_of_mul_lt_mul_right (show mult 4 t*a t<24*a t by
    rw [←mult_eq];omega)
  rw [mult_eq 3 t,mult_eq 4 t] at hd
  have h10 := Nat.lt_of_mul_lt_mul_right hd
  have he : mult 3 t=16 ∧ mult 4 t=18 := by omega
  have h11 : a (4*t)=18*a t := by rw [mult_eq 4 t,he.2]
  have h12 : a (3*t)=16*a t := by rw [mult_eq 3 t,he.1]
  exact ⟨he.1,he.2,by omega⟩

theorem five_second_short
    (h₁ : 31*a s < 2*a d) (h₂ : a (3*s)=16*a s) (h₃ : a (4*s)=18*a s)
    (h₄ : 4*a (4*t)<81*a s)
    (hp : u.Prime) (hu : 4*s<3*u) (hu' : 3*u<4*t)
    (hu₂ : d<2*u) (hu₃ : 2*u<3*s)
    (hQ : ∀ k, 1≤k → k≤3 → mult k (u-1)=mult k u) :
    False := by
  have ha := increasing (show s<u by omega)
  have hb := increasing (show d<2*u by omega)
  have hc := increasing hu₃
  have hd := increasing hu
  have he := increasing hu'
  have h₅ := scale_constant_dvd (by omega) hp (hQ 2 (by decide) (by decide))
  have h₆ := scale_constant_dvd (by omega) hp (hQ 3 (by decide) le_rfl)
  rw [show a 2=3 by decide] at h₅
  rw [show a 3=4 by decide] at h₆
  have h7 := Nat.lt_of_mul_lt_mul_right (show mult 2 u*a u < 16*a u by
    rw [←mult_eq];omega)
  have h8 := Nat.lt_of_mul_lt_mul_right (show 9*mult 2 u*a u < 8*mult 3 u*a u by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  have h9 := Nat.lt_of_mul_lt_mul_right (show 3*mult 3 u*a u < 4*mult 2 u*a u by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  clear * - h₅ h₆ h7 h8 h9
  omega

theorem five_windows_short (hs : 2^128 < s) (h : 2*d-1=5*s)
    (h₂ : a (3*s)=16*a s) (h₃ : a (4*s)=18*a s)
    (h₅ : a (2*d-2)≤24*a s) (h₆ : a (2*d)=31*a s+1)
    (h₇ : 31*a s<2*a d) :
    False := by
  norm_num at hs
  have hs' := increasing.id_le s
  have h₈ := increasing.monotone (show s ≤ 559*s/500 by omega)
  have hy := increasing (show 2*d-2<2*d by omega)
  obtain ⟨t,hp,ht,ht',htQ⟩ := A211384Short.sample (m:=559*s/500) (n:=2*d-2) (d:=4) (H:=32)
    (by decide) (by decide) (by norm_num;omega) (by omega) (by omega)
  have h₉ := increasing (show 4*t<2*d-2 by omega)
  have h₁₀ := (five_first_short (by omega) h₂ h₃ (by omega) hp
    (by omega) (by omega) htQ).2.2
  let n := min (4*t) (9*s/2)
  have h₁₁ : 19*3*(4*s/3) ≤ 17*n := by unfold n;omega
  have h₁₂ := increasing (show n<2*d by unfold n;omega)
  have h₁₃ := increasing.monotone (show s ≤ 4*s/3 by omega)
  obtain ⟨u,hu,hl,hl',huQ⟩ := A211384Short.sample (m:=4*s/3) (n:=n) (d:=3) (H:=32)
    (by decide) (by decide) (by norm_num;omega) h₁₁ (by omega)
  unfold n at hl'
  exact five_second_short h₇ h₂ h₃ h₁₀ hu (by omega) (by omega) (by omega) (by omega) huQ

end A211384Edge
#print axioms A211384Edge.five_windows_short
