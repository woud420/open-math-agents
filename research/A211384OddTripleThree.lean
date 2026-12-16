import A211384OddTripleOverlap

/-!
# Two fixed odd intervals for p=3
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

theorem Row.three_line (h : Row 3 q r) (l : ℕ) (hl : ¬2∣l) (ho : ¬3∣l)
    (hy : ∃ y, ¬2∣y ∧ ¬5∣y ∧ 5*y*l<6*q ∧ q≤y*l) :
    Line 3 q r (3*l) (5*l) := by
  obtain ⟨y,hy,hy',h₁,h₂⟩ := hy
  have h₃ := Nat.mul_le_mul_right l (by omega : 3≤5*y)
  exact h.interval l 5 y hl (by decide) hy ho ((Nat.Prime.coprime_iff_not_dvd
    (by decide : Nat.Prime 5)).mpr hy') (by omega) (by omega) h₂

theorem Row.three (h : Row 3 q r) (hq : 41≤q) (hq' : q≠97) : Loss 3 q r := by
  have ho := h.oq
  by_cases h₀ : 65≤q ∧ q≤69
  · have hh : q=67 := by
      have h₁ : q≠65 := by rintro rfl;have := h.hq;revert this;decide
      have h₂ : q≠69 := by rintro rfl;have := h.hq;revert this;decide
      omega
    subst q
    exact (h.three_line 7 (by decide) (by decide) ⟨11,by decide,by decide,by decide,by decide⟩).overlap
      (h.three_line 11 (by decide) (by decide) ⟨7,by decide,by decide,by decide,by decide⟩)
      (by decide) (by decide) (by decide) (by decide)
  have h₁ : q≠63 := by rintro rfl;have := h.hq;revert this;decide
  have h₂ : q≠93 := by rintro rfl;have := h.hq;revert this;decide
  have h₃ : q≠95 := by rintro rfl;have := h.hq;revert this;decide
  have h₄ : q≠99 := by rintro rfl;have := h.hq;revert this;decide
  have h₅ : q≠91 := by rintro rfl;have := h.hq;revert this;decide
  have h₆ : q≠51 := by rintro rfl;have := h.hq;revert this;decide
  have a₁ : Line 3 q r (3*5) (5*5) := by
    apply h.three_line 5 (by decide) (by decide)
    let y := 2*((q+4)/10)+1
    by_cases hd : 5∣y
    · refine ⟨y+2,?_,?_,?_,?_⟩ <;> dsimp [y] at * <;> omega
    refine ⟨y,?_,hd,?_,?_⟩ <;> dsimp [y] at * <;> omega
  have a₂ : Line 3 q r (3*7) (5*7) := by
    apply h.three_line 7 (by decide) (by decide)
    let y := 2*((q+6)/14)+1
    by_cases hd : 5∣y
    · refine ⟨y+2,?_,?_,?_,?_⟩ <;> dsimp [y] at * <;> omega
    refine ⟨y,?_,hd,?_,?_⟩ <;> dsimp [y] at * <;> omega
  exact a₁.overlap a₂ (by decide) (by omega) (by decide) (by decide)

end A211384OddTriple
#print axioms A211384OddTriple.Row.three
