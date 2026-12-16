import A211384ShortHighFour

/-!
# The middle point of the tripling row lies exactly halfway
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t : ℕ}

theorem high_midpoint (g : Grid t 9) (hh : mult 9 t=120)
    (h₃ : mult 3 t=12 ∨ mult 3 t=24) :
    2*a (3*t-1)=a (3*(t-1))+a (3*t) := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  obtain ⟨r,hr⟩ := g.2.1.odd_of_ne_two (by omega)
  have h₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₂ := increasing (show 3*t-1<3*t by omega)
  have h₄ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₅ := (show 3∣a 2 by decide).trans (term_dvd (show 2 ∣ 3*t-1 by omega))
  have h₆ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (3*t-1)))
  rw [mult_eq 3 (3*t-1)] at h₆
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide)] at h₁ ⊢
  rw [mult_eq 3 t] at h₂ ⊢
  rcases h₃ with h₃|h₃
  · rw [interior_ratio (i:=3) (j:=3) (k:=10) g (by omega)
      (by decide) (by decide) rfl (by omega : 3*(t-1)<3*t-1) (by omega) (by omega)] at h₆
    rw [h₃] at h₁ h₂ ⊢
    omega
  rw [interior_ratio (i:=3) (j:=3) (k:=5) g (by omega)
    (by decide) (by decide) rfl (by omega : 3*(t-1)<3*t-1) (by omega) (by omega)] at h₆
  rw [h₃] at h₁ h₂ ⊢
  omega

theorem early_double_middle (g : Grid t 9)
    (hm : 2*a (3*t-1)=a (3*(t-1))+a (3*t)) (hu : mult 6 t≤120) :
    2*a (2*t-1)<a (2*(t-1))+a (2*t) := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have gg := g.short (by decide : 6≤9)
  obtain ⟨k,hk⟩ := gg.transfer (by decide : 3∣6)
  obtain ⟨l,hl⟩ := gg.transfer (by decide : 2∣6)
  rw [mul_comm] at hk hl
  have h₁ := interior_ratio (i:=3) (j:=2) gg (by omega) (by decide) (by decide) rfl
    (by omega : 3*(t-1)<3*t-1) (by omega) hk
  have h₂ := interior_ratio (i:=2) (j:=3) gg (by omega) (by decide) (by decide) rfl
    (by omega : 2*(t-1)<2*t-1) (by omega) hl
  have h₃ := increasing (show 3*(2*t-1)<2*(3*t-1) by omega)
  rw [mult_eq 3 (2*t-1),mult_eq 2 (3*t-1),h₁,h₂] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_left h₃ (by decide : 0<2)
  rw [mul_left_comm 2 k,hm,mul_add] at h₄
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide),mult_eq 3 t,
    ←mul_assoc k,←mul_assoc k,←hk,hl,mul_assoc l,mul_assoc l,mul_left_comm 2 l,
    ←mul_add] at h₄
  rw [mult_eq 2 (t-1),g.2.2 2 (by decide) (by decide),mult_eq 2 t]
  exact Nat.lt_of_mul_lt_mul_left h₄

end A211384Short
#print axioms A211384Short.high_midpoint
#print axioms A211384Short.early_double_middle
