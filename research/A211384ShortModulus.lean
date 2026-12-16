import A211384ShortBlocks

/-!
# The only possible residue on the nine rows is one modulo 16380
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {t m : ℕ}

theorem ShortGrid.mod5 (h : ShortGrid t) : t%5=1 := by
  have h₀ := (show 128≤2^128 by decide).trans h.1.1
  have h₁ : ¬5∣t := fun hh => ((Nat.dvd_prime h.1.2.1).mp hh).elim (by omega) (by omega)
  have hr := h.2.1
  obtain ⟨h₂,h₃,h₄,_⟩ := h.2.2.2
  have hi : t%5 = 1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 := by omega
  rcases hi with e|e|e|e
  · exact e
  · exact (block h.1 h.2.2.1 (show Blocked 6 2 20 126 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 2 1 5 7 by unfold Blocked;decide +kernel)
      (by omega) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 4 1 15 56 by unfold Blocked;decide +kernel)
      (by omega) (by omega)).elim

theorem ShortGrid.mod7 (h : ShortGrid t) : t%7=1 := by
  have h₀ := (show 128≤2^128 by decide).trans h.1.1
  have h₁ : ¬7∣t := fun hh => ((Nat.dvd_prime h.1.2.1).mp hh).elim (by omega) (by omega)
  have hr := h.2.1
  obtain ⟨h₂,h₃,h₄,_⟩ := h.2.2.2
  have hi : t%7 = 1 ∨ t%7=2 ∨ t%7=3 ∨ t%7=4 ∨ t%7=5 ∨ t%7=6 := by omega
  rcases hi with e|e|e|e|e|e
  · exact e
  · exact (block h.1 h.2.2.1 (show Blocked 4 1 21 156 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 9 6 21 156 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 2 1 7 13 by unfold Blocked;decide +kernel)
      (by omega) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 3 1 14 39 by unfold Blocked;decide +kernel)
      (by omega) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 5 2 21 156 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim

theorem ShortGrid.mod13 (h : ShortGrid t) : t%13=1 := by
  have h₀ := (show 128≤2^128 by decide).trans h.1.1
  have h₁ : ¬13∣t := fun hh => ((Nat.dvd_prime h.1.2.1).mp hh).elim (by omega) (by omega)
  have hr := h.2.1
  obtain ⟨h₂,h₃,h₄,_⟩ := h.2.2.2
  have hi : t%13 = 1 ∨ t%13=2 ∨ t%13=3 ∨ t%13=4 ∨ t%13=5 ∨ t%13=6 ∨ t%13=7 ∨ t%13=8 ∨ t%13=9 ∨ t%13=10 ∨ t%13=11 ∨ t%13=12 := by omega
  rcases hi with e|e|e|e|e|e|e|e|e|e|e|e
  · exact e
  · exact (block h.1 h.2.2.1 (show Blocked 9 5 52 1800 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 5 2 39 800 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 8 6 26 225 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 3 2 13 25 by unfold Blocked;decide +kernel)
      (by omega) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 7 3 52 1800 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 2 1 13 25 by unfold Blocked;decide +kernel)
      (by omega) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 9 7 26 225 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 3 1 26 225 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 7 5 26 225 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 5 3 26 225 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim
  · exact (block h.1 h.2.2.1 (show Blocked 8 5 39 800 by unfold Blocked;decide +kernel)
      ((h.small (by decide)).trans (by decide)) (by omega)).elim

theorem nine_modulus (g : Grid t 9) (hl : m < 5*t) (hu : 9*t<2*m)
    (hh : mult 2 m=2) (hw : 4*a (m-1)≤3*a m) (ha : a (2*m)≤140*a (m/5))
    (he : ¬Earlier (2*m)) : t%16380=1 := by
  have h₀ := (nine_36 g hl hu hh hw ha he).1
  have h₁ := (nine_residue g hl hu hh hw ha he).2
  obtain ⟨hb,h₃,h₄,_⟩ := nine_ranges g hl hu hh hw ha he
  have h : ShortGrid t := ⟨g,h₀,nine_anchor g hl hu hh hw ha he,by omega,h₃,h₄,hb⟩
  have h₅ := h.mod5
  have h₇ := h.mod7
  have h₁₃ := h.mod13
  have h₉ : 16380∣t-1 := by
    have hx : 36∣t-1 := by omega
    have hy : 5∣t-1 := by omega
    have hz : 7∣t-1 := by omega
    have hu : 13∣t-1 := by omega
    exact Nat.lcm_dvd (Nat.lcm_dvd hx hy) (Nat.lcm_dvd hz hu)
  omega

end A211384Short
#print axioms A211384Short.ShortGrid.mod5
#print axioms A211384Short.ShortGrid.mod7
#print axioms A211384Short.ShortGrid.mod13
#print axioms A211384Short.nine_modulus
