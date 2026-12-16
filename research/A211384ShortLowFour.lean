import A211384ShortHighFour

/-!
# The low ninth quotient has the same restriction modulo four
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t : ℕ}

theorem low_mod_four (g : Grid t 9) (hh : mult 9 t=80)
    (h₃ : mult 3 t=8 ∨ mult 3 t=16) : t%4=1 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  obtain ⟨r,hr⟩ := g.2.1.odd_of_ne_two (by omega)
  by_contra! h
  have h₁ := increasing (show 9*(t-1)<3*(3*t-1) by omega)
  have h₂ := increasing (show 3*(3*t-1)<9*t by omega)
  have h₄ := OMA.A211384.prime_increment t (by omega) g.2.1
  rw [mult_eq 9 (t-1),g.2.2 9 (by decide) le_rfl,hh] at h₁
  rw [mult_eq 9 t,hh] at h₂
  have h₅ := (show 24∣a 12 by decide +kernel).trans (term_dvd
    (show 12 ∣ 3*(3*t-1) by omega))
  have h₆ : 5∣a (3*(3*t-1)) := by
    rw [mult_eq 3 (3*t-1)]
    apply dvd_mul_of_dvd_left
    rcases h₃ with h₃|h₃
    · rw [interior_ratio (i:=3) (j:=3) (k:=10) g (by omega)
        (by decide) (by decide) rfl (by omega : 3*(t-1)<3*t-1) (by omega) (by omega)]
      decide
    rw [interior_ratio (i:=3) (j:=3) (k:=5) g (by omega)
      (by decide) (by decide) rfl (by omega : 3*(t-1)<3*t-1) (by omega) (by omega)]
  have h₇ := (show Nat.Coprime 5 24 by decide).mul_dvd_of_dvd_of_dvd h₆ h₅
  change 120∣a (3*(3*t-1)) at h₇
  have h₈ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣t-1 by omega))
  omega

end A211384Short
#print axioms A211384Short.low_mod_four
