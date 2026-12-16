import A211384DilationGridBounds

/-!
# Interaction of the fifth, tenth and fifteenth rows
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384GreedyTable.Fifth

theorem grid_15 (t : ℕ) (g : Grid t 15) : 168 ≤ mult 15 t := by
  have h₀ := (g.short (by decide : 5≤15)).dvd (by decide)
  have h₁ := grid_five t (g.short (by decide))
  have h₂ := grid_14 t (g.short (by decide))
  have h₃ := g.lt (by decide : 14<15)
  have h₄ := g.dvd (by decide)
  rw [show a 5=7 by decide] at h₀
  rw [←table_eq 15 (by decide) (by decide),show table5 15=56 by decide +kernel] at h₄
  have h₅ := g.transfer (by decide : 5∣15)
  by_contra! h
  have h₆ : mult 15 t = 112 := by omega
  have h₇ : 28 ≤ mult 5 t := by
    by_contra! h'
    rw [h₆,show mult 5 t = 21 by omega] at h₅
    omega
  have h₈ := g.short (by decide : 10≤15)
  have h₉ := h₈.transfer (by decide : 5∣10)
  have h₁₀ := h₈.dvd (by decide)
  rw [show a 10=21 by decide] at h₁₀
  have h₁₂ := g.lt (by decide : 10<15)
  have h₁₃ : 84 ≤ mult 10 t := by
    by_contra! h'
    have h₁₄ := grid_10 t h₈
    obtain ⟨j,hj⟩ := h₉
    have h₁₅ := Nat.mul_le_mul_right j h₇
    have h₁₆ := h₈.lt (by decide : 5<10)
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega
  have h₁₄ := (g.short (by decide : 14≤15)).lt (by decide : 10<14)
  have h₁₅ := (g.short (by decide : 14≤15)).dvd (by decide)
  rw [←table_eq 14 (by decide) (by decide),show table5 14=39 by decide +kernel] at h₁₅
  omega

end A211384Global
#print axioms A211384Global.grid_15
