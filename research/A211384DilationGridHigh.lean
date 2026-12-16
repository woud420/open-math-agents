import A211384DilationGridFifteen

/-!
# Continuing the grid estimates through row twenty-six
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384GreedyTable.Fifth

theorem grid_16 (t : ℕ) (g : Grid t 16) : 216 ≤ mult 16 t := by
  have h₁ := g.lt (by decide : 15<16)
  have h₂ := grid_15 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 16 (by decide) (by decide),show table5 16=72 by decide +kernel] at h₃
  omega

theorem grid_17 (t : ℕ) (g : Grid t 17) : 219 ≤ mult 17 t := by
  have h₁ := g.lt (by decide : 16<17)
  have h₂ := grid_16 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 17 (by decide) (by decide),show table5 17=73 by decide +kernel] at h₃
  omega

theorem grid_18 (t : ℕ) (g : Grid t 18) : 240 ≤ mult 18 t := by
  have h₁ := g.lt (by decide : 17<18)
  have h₂ := grid_17 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 18 (by decide) (by decide),show table5 18=120 by decide +kernel] at h₃
  omega

theorem grid_19 (t : ℕ) (g : Grid t 19) : 242 ≤ mult 19 t := by
  have h₁ := g.lt (by decide : 18<19)
  have h₂ := grid_18 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 19 (by decide) (by decide),show table5 19=121 by decide +kernel] at h₃
  omega

theorem grid_20 (t : ℕ) (g : Grid t 20) : 252 ≤ mult 20 t := by
  have h₁ := g.lt (by decide : 19<20)
  have h₂ := grid_19 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 20 (by decide) (by decide),show table5 20=126 by decide +kernel] at h₃
  omega

theorem grid_21 (t : ℕ) (g : Grid t 21) : 312 ≤ mult 21 t := by
  have h₁ := g.lt (by decide : 20<21)
  have h₂ := grid_20 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 21 (by decide) (by decide),show table5 21=156 by decide +kernel] at h₃
  omega

theorem grid_22 (t : ℕ) (g : Grid t 22) : 396 ≤ mult 22 t := by
  have h₁ := g.lt (by decide : 21<22)
  have h₂ := grid_21 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 22 (by decide) (by decide),show table5 22=198 by decide +kernel] at h₃
  omega

theorem grid_23 (t : ℕ) (g : Grid t 23) : 398 ≤ mult 23 t := by
  have h₁ := g.lt (by decide : 22<23)
  have h₂ := grid_22 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 23 (by decide) (by decide),show table5 23=199 by decide +kernel] at h₃
  omega

theorem grid_24 (t : ℕ) (g : Grid t 24) : 432 ≤ mult 24 t := by
  have h₁ := g.lt (by decide : 23<24)
  have h₂ := grid_23 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 24 (by decide) (by decide),show table5 24=216 by decide +kernel] at h₃
  omega

theorem grid_25 (t : ℕ) (g : Grid t 25) : 434 ≤ mult 25 t := by
  have h₁ := g.lt (by decide : 24<25)
  have h₂ := grid_24 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 25 (by decide) (by decide),show table5 25=217 by decide +kernel] at h₃
  omega

theorem grid_26 (t : ℕ) (g : Grid t 26) : 450 ≤ mult 26 t := by
  have h₁ := g.lt (by decide : 25<26)
  have h₂ := grid_25 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [←table_eq 26 (by decide) (by decide),show table5 26=225 by decide +kernel] at h₃
  omega

end A211384Global
#print axioms A211384Global.grid_16
#print axioms A211384Global.grid_26
