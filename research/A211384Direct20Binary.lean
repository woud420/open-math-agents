import A211384Direct20Split
import A211384EdgeInitial

/-!
# The row at half the gap decreases strictly

Suppose 2r is the full gap and the two aligned quotients there are
V and V+1. If r is odd the even cofactor contains the doubling row
at 2r. If r is even the odd cofactor compares to its value at 4,
and that value already exceeds the value at 2.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple
variable {r s : ℕ}

private theorem chain (x y t : ℕ) (ht : 0<t) :
    mult (x*y) t=mult x (y*t)*mult y t := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
  rw [←mult_eq,mul_assoc x y,mul_assoc,←mult_eq y,←mult_eq]

theorem two_to_four (he : ¬Decrease n) (hl : 5≤l) (hc : 4*l<n) :
    mult l 2 < mult l 4 := by
  have h₀ : 2< mult 2 (l*2) := by
    by_cases h : l*2≤500
    · have h₁ := A211384Edge.initial_two (by omega : 7≤l*2) (by omega)
      rw [mult_eq 2 (l*2)] at h₁
      exact Nat.lt_of_mul_lt_mul_right h₁
    have := double_floor (small he) (by omega : 500≤l*2) (by omega)
    omega
  have h₁ := factor_identity l 2 (by decide : 0<2)
  rw [show mult 2 2=2 by decide,show 2*2=4 by decide,mul_comm (mult l 2)] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_right h₀
    ((by omega : 0<l).trans_le (mult_lower (by decide : 0<2) l))
  rw [h₁] at h₂
  exact Nat.lt_of_mul_lt_mul_left h₂

private theorem even_strict (he : ¬Decrease n) (hr : ¬2∣r) (hr' : 0<r)
    (hl : 0<l) (hv : 2∣l) (hz : l*(r*2)<n) (hq : 2< mult 2 (r*2)) :
    mult l 2< mult l (r*2) := by
  obtain ⟨s,hs⟩ := hv
  rw [mul_comm] at hs
  have h₀ : 0<s := by omega
  have h₁ := mono_product he h₀ (show 1<2*2 by decide) hr' (.inr hr)
    (by rw [hs] at hz; convert hz using 1;ring)
  rw [hs,chain _ _ _ (by decide),chain _ _ _ (by omega),show mult 2 2=2 by decide,
    mul_left_comm 2 r]
  exact (Nat.mul_lt_mul_of_pos_left hq
    (h₀.trans_le (mult_lower (by decide : 0<2*2) _))).trans_le (Nat.mul_le_mul_right _ h₁)

theorem binary_strict (he : ¬Decrease n) (hl : 2≤l) (hr : 2≤r) (hs : (l+1)*(r*2)<n)
    (ha : mult l (r*2)=V) (hb : mult (l+1) (r*2)=V+1) (hq : 6< mult 2 (r*2)) :
    mult r ((l+1)*2)< mult r (l*2) := by
  rcases (row_compare he (by omega) (by decide : 1<2) (by omega) hs ha hb).2.2
    with h|⟨h₀,h₁,_⟩
  · exact h
  exfalso
  have ht : 0<r*2 := by omega
  have h₂ := increasing.monotone (Nat.mul_le_mul_right (r*2) hl)
  rw [mult_eq 2 (r*2),mult_eq l (r*2),ha] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (pos _ ht)
  have h₄ : 5≤l := by
    by_contra! h
    have h₅ := increasing.monotone (show l*2≤4*2 by omega)
    rw [mult_eq l 2,h₀,mult_eq 4 2,show mult 4 2=6 by decide] at h₅
    have := Nat.le_of_mul_le_mul_right h₅ (pos _ (by decide : 0<2))
    omega
  have both (b : ℕ) (hbl : l≤b) (hbu : b≤l+1)
      (heq : mult b 2=mult b (r*2)) (hc : 2∣b ↔ ¬2∣r) : False := by
    have h₅ := (Nat.mul_le_mul_right (r*2) hbu).trans_lt hs
    by_cases h : 2∣r
    · obtain ⟨s,h₆⟩ := h
      have h₇ : ¬2∣b := fun hh => hc.mp hh ⟨s,h₆⟩
      have h₈ : r*2=s*4 := by omega
      rw [h₈] at heq h₅
      have h₉ := Nat.mul_le_mul_left b (show 4 ≤ s*4 by omega)
      have h₁₀ := two_to_four he (by omega : 5≤b) (by rw [mul_comm];omega)
      have := mono_product he (by omega : 0<b) (by decide : 1<4)
        (by omega : 0<s) (.inl h₇) (by rwa [mul_assoc])
      omega
    exact (even_strict he h (by omega) (by omega) (hc.mpr h) h₅ (by omega)).ne heq
  rcases (show (2∣l ↔ ¬2∣r) ∨ (2∣l+1 ↔ ¬2∣r) by omega) with h|h
  · exact both l le_rfl (by omega) (h₀.trans ha.symm) h
  exact both (l+1) (by omega) le_rfl (h₁.trans hb.symm) h

end A211384Direct20
#print axioms A211384Direct20.binary_strict
