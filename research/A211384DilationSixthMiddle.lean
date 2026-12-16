import A211384DilationSixthPrimes
import A211384EdgeFourth

/-!
# Midpoint obstruction on two consecutive fourth multiples
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t d : ℕ}

theorem scale_constant_dvd {k : ℕ} (ht : 3 ≤ t) (hp : t.Prime)
    (hc : mult k (t-1)=mult k t) : a k ∣ mult k t := by
  have h₀ := term_dvd (dvd_mul_right k (t-1))
  have h₁ := term_dvd (dvd_mul_right k t)
  rw [mult_eq k (t-1),hc] at h₀
  rw [mult_eq k t,OMA.A211384.prime_increment t ht hp,mul_add,mul_one] at h₁
  have h₂ := Nat.dvd_sub h₁ h₀
  rwa [Nat.add_sub_cancel_left] at h₂

theorem fourth_middle (ht : 20 ≤ t) (hp : t.Prime)
    (hb : mult 2 t=3) (hb' : mult 2 (t-1)=mult 2 t)
    (hd : mult 4 t=6 ∨ mult 4 t=12) (hd' : mult 4 (t-1)=mult 4 t) :
    False := by
  have h₀ := OMA.A211384.prime_increment t (by omega) hp
  have h₁ : t-1≤a (t-1) := increasing.id_le _
  have h₂ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₃ := increasing (show 2*t-1<2*t by omega)
  have h₄ := increasing (show 4*(t-1)<2*(2*t-1) by omega)
  have h₅ := increasing (show 2*(2*t-1)<4*t by omega)
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (2*t-1)))
  rw [mult_eq 2 (t-1),hb',hb] at h₂
  rw [mult_eq 2 t,hb] at h₃
  rw [mult_eq 4 (t-1),hd'] at h₄
  rw [mult_eq 4 t] at h₅
  have h₇ := mult_eq 2 (2*t-1)
  rcases hd with hh|hh
  · rw [hh] at h₄ h₅
    have h₈ := mult_lower (show 0<2*t-1 by omega) 2
    rcases h₈.eq_or_lt with h|h
    · rw [←h] at h₇
      omega
    have := Nat.mul_le_mul_right (a (2*t-1)) h
    omega
  rw [hh] at h₄ h₅
  rcases lt_trichotomy (mult 2 (2*t-1)) 4 with h|h|h
  · have := Nat.mul_le_mul_right (a (2*t-1)) (show mult 2 (2*t-1)≤3 by omega)
    omega
  · rw [h] at h₇
    omega
  have := Nat.mul_le_mul_right (a (2*t-1)) h
  omega

end A211384Global
#print axioms A211384Global.scale_constant_dvd
#print axioms A211384Global.fourth_middle
