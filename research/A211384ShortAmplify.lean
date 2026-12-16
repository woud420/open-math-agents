import A211384ShortAnchor

/-!
# A common divisor of 655200 at the preceding term
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m t : ℕ}

theorem nine_anchor (g : Grid t 9) (hl : m < 5*t) (hu : 9*t<2*m)
    (hh : mult 2 m=2) (hw : 4*a (m-1)≤3*a m) (ha : a (2*m)≤140*a (m/5))
    (he : ¬Earlier (2*m)) : 655200∣a (t-1) := by
  have h₂ := (nine_residue g hl hu hh hw ha he).2
  have hr := (nine_36 g hl hu hh hw ha he).1
  obtain ⟨hb,h₃,h₄,h₆⟩ := nine_ranges g hl hu hh hw ha he
  obtain ⟨ha₂,ha₃,ha₄,ha₆⟩ := table_floor
  have hl₂ := ha₂.trans (row_floor g hr (by decide) (by decide))
  have hl₃ := ha₃.trans (row_floor g hr (by decide) (by decide))
  have hl₄ := ha₄.trans (row_floor g hr (by decide) (by decide))
  have hl₆ := ha₆.trans (row_floor g hr (by decide) (by decide))
  have h₀ : 1440∣a (t-1) := by rcases h₂ with e|e <;> rw [e] at hl₂ <;> omega
  have h₁ : 13∣a (t-1) := by
    have h := (g.short (by decide : 3≤9)).dvd (by decide)
    rw [show a 3=4 by decide] at h
    have := mult_lower g.2.1.pos 3
    exact ((by decide : Nat.Prime 13).dvd_mul.mp hl₃).resolve_left (by omega)
  have h₅ : 7∣a (t-1) := by
    have h := (g.short (by decide : 4≤9)).dvd (by decide)
    rw [show a 4=6 by decide] at h
    have := mult_lower g.2.1.pos 4
    exact ((by decide : Nat.Prime 7).dvd_mul.mp hl₄).resolve_left (by omega)
  have h₇ : 25∣a (t-1) := by
    have h := (g.short (by decide : 6≤9)).dvd (by decide)
    rw [show a 6=12 by decide +kernel] at h
    have ht := g.lt (by decide : 6<9)
    have hc : ¬5∣mult 6 t := by
      have ht' : mult 6 t=48 ∨ mult 6 t=72 ∨ mult 6 t=84 ∨ mult 6 t=96 ∨ mult 6 t=108 := by omega
      rcases ht' with h'|h'|h'|h'|h' <;> omega
    exact (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hc).pow_left 2).dvd_of_dvd_mul_left hl₆
  exact (show 655200=Nat.lcm (Nat.lcm 1440 13) (Nat.lcm 7 25) by decide) ▸
    Nat.lcm_dvd (Nat.lcm_dvd h₀ h₁) (Nat.lcm_dvd h₅ h₇)

end A211384Short
#print axioms A211384Short.nine_anchor
