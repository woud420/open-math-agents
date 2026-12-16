import A211384ShortFreeNine

/-!
# The residue modulo thirty-six from the sole remaining ninth quotient
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {t N : ℕ}

theorem free_twelve (g : Grid t 9) (hu : 9*t≤N) (he : ¬Earlier N)
    (ha : mult 9 t<160) : t%12=1 := by
  obtain ⟨hb,_,hc,hd⟩ := free_nine g hu he ha
  have h₃ : mult 3 t=12 ∨ mult 3 t=24 := .inl hc
  have h₄ := high_mod_four g hb h₃
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ : ¬3∣t := fun hh => ((Nat.dvd_prime g.2.1).mp hh).elim (by omega) (by omega)
  rcases hd with h|h
  · have hp := (twin_pair g h (by omega) he).1
    have hx : ¬3∣2*t-1 := fun hh => ((Nat.dvd_prime hp).mp hh).elim (by omega) (by omega)
    have : t%3=1 := by omega
    omega
  have h₅ := early_double_middle g (high_midpoint g hb h₃) (by have := g.lt (by decide : 6<9);omega)
  have h₆ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₇ := increasing (show 2*(t-1)<2*t-1 by omega)
  rw [mult_eq 2 (t-1),g.2.2 2 (by decide) (by decide),h] at h₅ h₇
  rw [mult_eq 2 t,h] at h₅
  by_contra! h'
  have hs : t%3=2 := by
    have h₀' : t%3≠1 := by omega
    omega
  have h₈ := (show 4∣a 3 by decide).trans (term_dvd (show 3∣2*t-1 by omega))
  have h₉ := (show 6∣a 4 by decide).trans (term_dvd (show 4∣t-1 by omega))
  omega

private theorem free_block {i x : ℕ} (g : Grid t 9) (hi : 1 ≤ i) (hu : i<9)
    (hl : i*(t-1)<x) (hb : x < i*t) (hd : 18∣x)
    (hc : mult 9 t≤120) (ha : 120∣a (t-1)) : False := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := increasing hl
  have h₂ := increasing hb
  have h₃ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₄ := (show 120∣a 18 by decide +kernel).trans (term_dvd hd)
  have h₅ := dvd_mul_of_dvd_right ha (mult i t)
  have h₆ := g.lt hu
  rw [mult_eq i (t-1),g.2.2 i hi hu.le] at h₁
  rw [mult_eq i t,h₃,mul_add,mul_one] at h₂
  omega

theorem free_thirty_six (g : Grid t 9) (hu : 9*t≤N) (he : ¬Earlier N)
    (ha : mult 9 t<160) : t%36=1 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := free_twelve g hu he ha
  obtain ⟨h₂,_,h₃,_⟩ := free_nine g hu he ha
  have h₄ := (show 24∣a 12 by decide +kernel).trans (term_dvd (show 12∣t-1 by omega))
  have h₅ := (show 120∣a 18 by decide +kernel).trans
    (term_dvd (show 18∣3*(t-1) by omega))
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide)] at h₅
  rw [h₃] at h₅
  have h₆ : 120∣a (t-1) := by omega
  rcases (show t%36=1 ∨ t%36=13 ∨ t%36=25 by omega) with h|h|h
  · exact h
  · exact (free_block (i:=7) (x:=7*t-1) g (by decide) (by decide)
      (by omega) (by omega) (by omega) h₂.le h₆).elim
  exact (free_block (i:=8) (x:=8*t-2) g (by decide) (by decide)
    (by omega) (by omega) (by omega) h₂.le h₆).elim

end A211384Short
#print axioms A211384Short.free_twelve
#print axioms A211384Short.free_thirty_six
