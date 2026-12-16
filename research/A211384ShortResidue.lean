import A211384ShortLowFour
import A211384ShortHighDouble

/-!
# Every steady prime in the first ninth of the interval is one modulo twelve
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t m : ℕ}

private theorem prime_three (hp : t.Prime) (ht : 3<t) : ¬3∣t := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

theorem nine_residue (g : Grid t 9) (hl : m < 5*t) (hu : 9*t<2*m)
    (hh : mult 2 m=2) (hw : 4*a (m-1)≤3*a m) (ha : a (2*m)≤140*a (m/5))
    (he : ¬Earlier (2*m)) :
    t%12=1 ∧ (mult 2 t=3 ∨ mult 2 t=6) := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := prime_three g.2.1 (by omega)
  have h₂ : mult 2 t=3 → t%3=1 := by
    intro h
    have := prime_three (twin_pair g h (by omega) he).1 (by omega)
    omega
  rcases nine_split g hl hu hh hw ha with ⟨hb,h,hc,hd⟩|⟨hb,_,hc⟩
  · have h₃ := low_mod_four g hb (low_exact g hl hu hb hc hd he).1
    exact ⟨by have := h₂ h;omega,.inl h⟩
  have h₃ := high_triple g hu hb hc he
  have h₄ := high_mod_four g hb h₃
  rcases high_double g hb hl hu hh hw with h|h
  · exact ⟨by have := h₂ h;omega,.inl h⟩
  refine ⟨?_,.inr h⟩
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

end A211384Short
#print axioms A211384Short.nine_residue
