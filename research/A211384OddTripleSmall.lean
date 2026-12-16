import A211384OddTripleOverlap

/-!
# Small odd primes, except for finitely many pairs
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

theorem Row.five (h : Row 5 q r) (hq : 9≤q)
    (h11 : q≠11) (h13 : q≠13) (h17 : q≠17) (h23 : q≠23) (h41 : q≠41) (h43 : q≠43) : Loss 5 q r := by
  have ho := h.oq
  have h15 : q≠15 := by rintro rfl;have := h.hq;revert this;decide
  let l := 2*((q+2)/6)+1
  by_cases hd : 5∣l
  · apply h.fixed (by decide) (by omega) (l+2) 7 3 (by dsimp [l];omega)
      (by decide) (by decide) (by omega) (by decide) <;> dsimp [l] at * <;> omega
  apply h.fixed (by decide) (by omega) l 7 3 (by dsimp [l];omega)
    (by decide) (by decide) hd (by decide) <;> dsimp [l] at * <;> omega

theorem Row.seven (h : Row 7 q r) (hq : 13≤q)
    (h17 : q≠17) (h29 : q≠29) : Loss 7 q r := by
  have ho := h.oq
  have h27 : q≠27 := by rintro rfl;have := h.hq;revert this;decide
  have h33 : q≠33 := by rintro rfl;have := h.hq;revert this;decide
  have h35 : q≠35 := by rintro rfl;have := h.hq;revert this;decide
  by_cases h19 : q=19
  · subst q
    exact (h.direct 37 (by decide) (by decide) (by decide)).overlap
      (h.interval 5 9 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  by_cases h31 : q=31
  · subst q
    exact (h.interval 3 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).overlap
      (h.direct 43 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  let l := 2*((q+4)/10)+1
  by_cases hd : 7∣l
  · apply h.fixed (by decide) (by omega) (l+2) 11 5 (by dsimp [l];omega)
      (by decide) (by decide) (by omega) (by decide) <;> dsimp [l] at * <;> omega
  apply h.fixed (by decide) (by omega) l 11 5 (by dsimp [l];omega)
    (by decide) (by decide) hd (by decide) <;> dsimp [l] at * <;> omega

theorem Row.eleven (h : Row 11 q r) (hq : 21≤q) : Loss 11 q r := by
  have ho := h.oq
  have h25 : q≠25 := by rintro rfl;have := h.hq;revert this;decide
  have h27 : q≠27 := by rintro rfl;have := h.hq;revert this;decide
  have h39 : q≠39 := by rintro rfl;have := h.hq;revert this;decide
  have h65 : q≠65 := by rintro rfl;have := h.hq;revert this;decide
  have h69 : q≠69 := by rintro rfl;have := h.hq;revert this;decide
  by_cases h23 : q=23
  · subst q
    exact (h.direct 35 (by decide) (by decide) (by decide)).overlap
      (h.interval 3 17 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  by_cases h37 : q=37
  · subst q
    exact (h.interval 3 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).overlap
      (h.direct 67 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  by_cases h67 : q=67
  · subst q
    exact (h.interval 3 19 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).overlap
      (h.interval 5 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  by_cases h71 : q=71
  · subst q
    exact (h.interval 3 19 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).overlap
      (h.interval 5 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  let l := 2*((q+6)/14)+1
  by_cases hd : 11∣l
  · apply h.fixed (by decide) (by omega) (l+2) 15 7 (by dsimp [l];omega)
      (by decide) (by decide) (by omega) (by decide) <;> dsimp [l] at * <;> omega
  apply h.fixed (by decide) (by omega) l 15 7 (by dsimp [l];omega)
    (by decide) (by decide) hd (by decide) <;> dsimp [l] at * <;> omega

end A211384OddTriple
#print axioms A211384OddTriple.Row.five
#print axioms A211384OddTriple.Row.seven
#print axioms A211384OddTriple.Row.eleven
