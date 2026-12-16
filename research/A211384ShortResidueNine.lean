import A211384ShortResidue

/-!
# The seventh and eighth rows force a stronger residue modulo nine
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t m : ℕ}

private theorem no_eighteen {i x : ℕ} (g : Grid t 9) (hi : 1 ≤ i) (hu : i<9)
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

theorem nine_36 (g : Grid t 9) (hl : m < 5*t) (hu : 9*t<2*m)
    (hh : mult 2 m=2) (hw : 4*a (m-1)≤3*a m) (ha : a (2*m)≤140*a (m/5))
    (he : ¬Earlier (2*m)) : t%36=1 ∧ 120∣a (t-1) := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := (nine_residue g hl hu hh hw ha he).1
  have h₂ : mult 9 t ≤ 120 ∧
      (mult 3 t = 8 ∨ mult 3 t = 12 ∨ mult 3 t = 16 ∨ mult 3 t = 24) := by
    rcases nine_split g hl hu hh hw ha with ⟨hb,_,hc,hd⟩|⟨hb,_,hc⟩
    · obtain h|h := (low_exact g hl hu hb hc hd he).1 <;> omega
    obtain h|h := high_triple g hu hb hc he <;> omega
  obtain ⟨h₂,h₃⟩ := h₂
  have h₄ := (show 24∣a 12 by decide +kernel).trans (term_dvd (show 12∣t-1 by omega))
  have h₅ := (show 120∣a 18 by decide +kernel).trans
    (term_dvd (show 18∣3*(t-1) by omega))
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide)] at h₅
  have h₆ : 120∣a (t-1) := by
    rcases h₃ with h|h|h|h <;> rw [h] at h₅ <;> omega
  refine ⟨?_,h₆⟩
  rcases (show t%36=1 ∨ t%36=13 ∨ t%36=25 by omega) with h|h|h
  · exact h
  · exact (no_eighteen (i:=7) (x:=7*t-1) g (by decide) (by decide)
      (by omega) (by omega) (by omega) h₂ h₆).elim
  exact (no_eighteen (i:=8) (x:=8*t-2) g (by decide) (by decide)
    (by omega) (by omega) (by omega) h₂ h₆).elim

end A211384Short
#print axioms A211384Short.nine_36
