import A211384TenthRestriction

/-!
# Crossing two prime intervals at scales three and four
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global

variable {t u s d : ℕ}

theorem five_pair_order
    (ht : s<t) (hu : t<u) (h : 2*u<3*t)
    (hc : 20*a s<a (2*u)) (hd : 24*a s<a (3*u))
    (he : 5*a (4*t)<124*a s) (hf : 5*a (3*u)<124*a s)
    (h₃ : 4∣mult 3 t) (h₄ : 6∣mult 4 t)
    (h₅ : 3∣mult 2 u) (h₆ : 4∣mult 3 u) : False := by
  have ha := increasing ht
  have hb := increasing hu
  have hx := increasing h
  have hy := increasing (show 3*t < 4*t by omega)
  have hz := increasing (show 2*u < 3*u by omega)
  have h₇ := Nat.lt_of_mul_lt_mul_right (show mult 4 t*a t<25*a t by rw [←mult_eq];omega)
  have h₈ := Nat.lt_of_mul_lt_mul_right (show mult 3 u*a u<25*a u by rw [←mult_eq];omega)
  have h₉ := Nat.lt_of_mul_lt_mul_right (show 25*mult 4 t*a t<31*mult 3 t*a t by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  have h₁₀ := Nat.lt_of_mul_lt_mul_right (show 25*mult 3 u*a u<31*mult 2 u*a u by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  rw [mult_eq 3 t,mult_eq 4 t] at hy
  rw [mult_eq 2 u,mult_eq 3 u] at hz
  have h₁₁ := Nat.lt_of_mul_lt_mul_right hy
  have h₁₂ := Nat.lt_of_mul_lt_mul_right hz
  have h₁₃ : mult 2 u < mult 3 t := by
    rw [mult_eq 2 u,mult_eq 3 t] at hx
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ hb.le).trans_lt hx)
  have h₁₄ : (mult 3 t=16 ∧ mult 4 t=18) ∨ (mult 3 t=20 ∧ mult 4 t=24) := by
    clear * - h₃ h₄ h₇ h₉ h₁₁
    have hh : mult 4 t=0 ∨ mult 4 t=6 ∨ mult 4 t=12 ∨ mult 4 t=18 ∨ mult 4 t=24 := by omega
    rcases hh with h|h|h|h|h <;> omega
  have h₁₅ : (mult 2 u=15 ∧ mult 3 u=16) ∨ (mult 2 u=18 ∧ mult 3 u=20) := by
    clear * - h₅ h₆ h₈ h₁₀ h₁₂ h₁₃ h₁₄
    have hh : mult 2 u=0 ∨ mult 2 u=3 ∨ mult 2 u=6 ∨ mult 2 u=9 ∨ mult 2 u=12 ∨ mult 2 u=15 ∨ mult 2 u=18 := by omega
    rcases hh with h|h|h|h|h|h|h <;> omega
  rw [mult_eq 2 u,mult_eq 3 t] at hx
  rw [mult_eq 3 u] at hd
  rw [mult_eq 4 t] at he
  clear * - hx hd he h₁₃ h₁₄ h₁₅
  rcases h₁₄ with ⟨hp,hr⟩|⟨hp,hr⟩ <;> rcases h₁₅ with ⟨hw,hv⟩|⟨hw,hv⟩ <;>
    rw [hw,hp] at hx <;> rw [hv] at hd <;> rw [hr] at he <;> omega

end A211384Edge
#print axioms A211384Edge.five_pair_order
