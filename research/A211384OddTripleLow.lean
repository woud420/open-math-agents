import A211384OddTripleShort

/-!
# The small odd primes with logarithmic losses
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

theorem Row.wint (h : Row p q r B)
    (l x y : ℕ) (hl : ¬2∣l) (hx : ¬2∣x) (hy : ¬2∣y)
    (ho : ¬p∣l) (hc : x.Coprime y)
    (h₀ : p*l<2*(p*q)) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l) :
    Line p q r B (p*l) (x*l) (Nat.log 3 l+Nat.log 3 x*Nat.log 3 y) :=
  h.interval l x y hl hx hy ho
    (by intro t ht hd₁ hd₂;exact ht.not_dvd_one (hc ▸ Nat.dvd_gcd hd₁ hd₂ : t∣1)) h₀ h₁ h₂

theorem Row.five (h : Row 5 q r B) (hq : 9≤q)
    (h11 : q≠11) (h13 : q≠13) (h17 : q≠17) (h23 : q≠23) (h41 : q≠41) (h43 : q≠43) : Cost 5 q r B := by
  have ho := h.oq
  have h15 : q≠15 := by rintro rfl;have := h.hq;revert this;decide
  let l := 2*((q+2)/6)+1
  by_cases hd : 5∣l
  · apply h.narrow (by decide) (by omega) (l+2) 7 3 (by dsimp [l];omega)
      (by decide) (by decide) (by omega) (by decide) (by decide) <;>
    dsimp [l] at * <;> first | omega | exact .inl ⟨by decide,by omega⟩
  apply h.narrow (by decide) (by omega) l 7 3 (by dsimp [l];omega)
    (by decide) (by decide) hd (by decide) (by decide) <;>
    dsimp [l] at * <;> first | omega | exact .inl ⟨by decide,by omega⟩

theorem Row.seven (h : Row 7 q r B) (hq : 13≤q)
    (h17 : q≠17) (h29 : q≠29) : Cost 7 q r B := by
  have ho := h.oq
  have h27 : q≠27 := by rintro rfl;have := h.hq;revert this;decide
  have h33 : q≠33 := by rintro rfl;have := h.hq;revert this;decide
  have h35 : q≠35 := by rintro rfl;have := h.hq;revert this;decide
  by_cases h19 : q=19
  · subst q
    exact h.overlap (h.direct 37 (by decide) (by decide) (by decide))
      (h.wint 5 9 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h31 : q=31
  · subst q
    exact h.overlap (h.wint 3 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h.direct 43 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let l := 2*((q+4)/10)+1
  by_cases hd : 7∣l
  · apply h.narrow (by decide) (by omega) (l+2) 11 5 (by dsimp [l];omega)
      (by decide) (by decide) (by omega) (by decide) (by decide) <;>
    dsimp [l] at * <;> first | omega | exact .inl ⟨by decide,by omega⟩
  apply h.narrow (by decide) (by omega) l 11 5 (by dsimp [l];omega)
    (by decide) (by decide) hd (by decide) (by decide) <;>
    dsimp [l] at * <;> first | omega | exact .inl ⟨by decide,by omega⟩

theorem Row.eleven (h : Row 11 q r B) (hq : 21≤q) (hu : q<560) : Cost 11 q r B := by
  have ho := h.oq
  have h25 : q≠25 := by rintro rfl;have := h.hq;revert this;decide
  have h27 : q≠27 := by rintro rfl;have := h.hq;revert this;decide
  have h39 : q≠39 := by rintro rfl;have := h.hq;revert this;decide
  have h65 : q≠65 := by rintro rfl;have := h.hq;revert this;decide
  have h69 : q≠69 := by rintro rfl;have := h.hq;revert this;decide
  by_cases h23 : q=23
  · subst q
    exact h.overlap (h.direct 35 (by decide) (by decide) (by decide))
      (h.wint 3 17 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h37 : q=37
  · subst q
    exact h.overlap (h.wint 3 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h.direct 67 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h67 : q=67
  · subst q
    exact h.overlap (h.wint 3 19 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h.wint 5 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h71 : q=71
  · subst q
    exact h.overlap (h.wint 3 19 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (h.wint 5 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let l := 2*((q+6)/14)+1
  by_cases hd : 11∣l
  · apply h.narrow (by decide) (by omega) (l+2) 15 7 (by dsimp [l];omega)
      (by decide) (by decide) (by omega) (by decide) (by decide) <;>
    dsimp [l] at * <;> omega
  apply h.narrow (by decide) (by omega) l 15 7 (by dsimp [l];omega)
    (by decide) (by decide) hd (by decide) (by decide) <;>
    dsimp [l] at * <;> omega


theorem Row.three_line (h : Row 3 q r B) (l : ℕ) (hl : ¬2∣l) (ho : ¬3∣l)
    (hy : ∃ y, ¬2∣y ∧ ¬5∣y ∧ 5*y*l<6*q ∧ q≤y*l) :
    Line 3 q r B (3*l) (5*l) (Nat.log 3 (2*q)) := by
  obtain ⟨y,hy,hy',h₁,h₂⟩ := hy
  have h₃ := Nat.mul_le_mul_right l (by omega : 3≤5*y)
  exact (h.prime_line l 5 y hl (by decide) hy ho (by decide) hy'
    (by omega) (by omega) h₂).raise h (logs (by omega) (by omega) (by rw [mul_comm];rw [mul_assoc] at h₁;omega))

theorem Row.three (h : Row 3 q r B) (hq : 41≤q) (hq' : q≠97) : Cost 3 q r B := by
  have ho := h.oq
  by_cases h₀ : 65≤q ∧ q≤69
  · have hh : q=67 := by
      have h₁ : q≠65 := by rintro rfl;have := h.hq;revert this;decide
      have h₂ : q≠69 := by rintro rfl;have := h.hq;revert this;decide
      omega
    subst q
    exact h.overlap (h.three_line 7 (by decide) (by decide) ⟨11,by decide,by decide,by decide,by decide⟩)
      (h.three_line 11 (by decide) (by decide) ⟨7,by decide,by decide,by decide,by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁ : q≠63 := by rintro rfl;have := h.hq;revert this;decide
  have h₂ : q≠93 := by rintro rfl;have := h.hq;revert this;decide
  have h₃ : q≠95 := by rintro rfl;have := h.hq;revert this;decide
  have h₄ : q≠99 := by rintro rfl;have := h.hq;revert this;decide
  have h₅ : q≠91 := by rintro rfl;have := h.hq;revert this;decide
  have h₆ : q≠51 := by rintro rfl;have := h.hq;revert this;decide
  have a₁ : Line 3 q r B (3*5) (5*5) (Nat.log 3 (2*q)) := by
    apply h.three_line 5 (by decide) (by decide)
    let y := 2*((q+4)/10)+1
    by_cases hd : 5∣y
    · refine ⟨y+2,?_,?_,?_,?_⟩ <;> dsimp [y] at * <;> omega
    refine ⟨y,?_,hd,?_,?_⟩ <;> dsimp [y] at * <;> omega
  have a₂ : Line 3 q r B (3*7) (5*7) (Nat.log 3 (2*q)) := by
    apply h.three_line 7 (by decide) (by decide)
    let y := 2*((q+6)/14)+1
    by_cases hd : 5∣y
    · refine ⟨y+2,?_,?_,?_,?_⟩ <;> dsimp [y] at * <;> omega
    refine ⟨y,?_,hd,?_,?_⟩ <;> dsimp [y] at * <;> omega
  exact h.overlap a₁ a₂ (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by unfold allowance;split <;> omega)


end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.three
#print axioms A211384OddTriple.Weighted.Row.five
#print axioms A211384OddTriple.Weighted.Row.seven
#print axioms A211384OddTriple.Weighted.Row.eleven
