import A211384Aligned20Residue

/-!
# Strict prime drops confined to square-root factors
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

/-- The three small rectangles have the same pair of side lengths.
The middle comparison at p−1 and q−1 follows from monotonicity. -/
theorem square_localized (h : Aligned n p q l V) (hl : l=r^2)
    (hv : ∀ i : ℕ, V≠ i^2) :
    Cross r r (q-p) ∨ Cross r r (r*(q-p)) ∨ Cross r r (q-1) := by
  have hr : 0<r := by
    by_contra! hh
    have hh₁ := h.size
    rw [hl,show r=0 by omega] at hh₁;omega
  have hd : r∣l := by rw [hl,sq];exact dvd_mul_right ..
  have ht := Nat.sub_pos_of_lt h.order
  have hq : 0<q-1 := by have := h.order;have := h.odd;omega
  by_contra! h'
  obtain ⟨ha,hb,hc⟩ := h'
  have h₀ := le_of_not_gt (mt (find_cross hr hr ht) ha)
  have h₁ := le_of_not_gt (mt (find_cross hr hr (Nat.mul_pos hr ht)) hb)
  have h₂ := h.monotone (Nat.le_of_dvd h.size hd) (i:=p-1) (j:=q-1) le_rfl
    (by have := h.order;omega) (by omega)
  rw [h.cofactor.1,hl,sq,mul_assoc] at h₂
  have h₃ := le_of_not_gt (mt (find_cross hr hr hq) hc)
  have fac (x : ℕ) (hx : 0<x) : mult l x=mult r (r*x)*mult r x := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
    rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,hl,sq,mul_assoc]
  obtain ⟨B,f,_⟩ := h.grid
  have h₄ := f.left
  have h₅ := h.quotients.2.2.2.1
  rw [fac _ ht] at h₄
  rw [fac _ hq] at h₅
  have h₆ := Nat.le_mul_of_pos_right V f.factor
  have h₇ := Nat.mul_le_mul h₁ h₀
  have h₈ := Nat.mul_le_mul h₂ (h₁.trans h₂)
  have h₉ := Nat.mul_le_mul_right (mult r (q-1)) h₃
  apply hv (mult r (q-1))
  rw [sq];omega

private theorem odd_value (hv : V%3=2) (i : ℕ) : V≠ i^2 := by
  rintro rfl
  rw [sq,Nat.mul_mod] at hv
  have := Nat.mod_lt i (by decide : 0<3)
  interval_cases hi : i%3 <;> omega

private theorem fifth_value (hv : 7∣V+1) (i : ℕ) : V≠ i^2 := by
  rintro rfl
  have hh : i^2%7=6 := by omega
  rw [sq,Nat.mul_mod] at hh
  have := Nat.mod_lt i (by decide : 0<7)
  interval_cases hi : i%7 <;> omega

theorem square_modular (h : Aligned n p q l V) (hl : l=r^2)
    (ho : ¬2∣l ∨ 5∣l+1) :
    Cross r r (q-p) ∨ Cross r r (r*(q-p)) ∨ Cross r r (q-1) := by
  apply h.square_localized hl
  rcases ho with ho|ho
  · exact odd_value (h.odd_residue ho)
  exact fifth_value ((show 7∣a 5 by decide).trans ((term_dvd ho).trans h.quotients.2.2.2.2.1))

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.square_localized
#print axioms A211384Reflect19.Aligned.square_modular
