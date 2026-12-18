import A211384Aligned20Internal

/-!
# A constant quotient on the full dilated interval
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem squeeze (_ht : 0<t) (hh : t≤ i) (hi : i ≤ j)
    (h₀ : mult r t=R) (h₁ : mult r j=R)
    (h₂ : R*(a j-a t)<a t) : mult r i=R := by
  have hs := increasing.monotone (Nat.mul_le_mul_left r hh)
  have hu := increasing.monotone (Nat.mul_le_mul_left r hi)
  rw [mult_eq, mult_eq, h₀] at hs
  rw [mult_eq, mult_eq, h₁] at hu
  have h₃ := increasing.monotone hh
  have h₄ := increasing.monotone hi
  have h₅ := Nat.mul_le_mul_left R h₄
  have h₆ := Nat.mul_le_mul_left R h₃
  rw [Nat.mul_sub] at h₂
  rcases lt_trichotomy (mult r i) R with h|h|h
  · have := Nat.mul_le_mul_right (a i) h
    rw [Nat.succ_mul] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right (a i) h
  rw [Nat.succ_mul] at this
  omega

theorem lift_odd (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : r*s=l) (hs : 2≤ s)
    (hi : s*(p-1)≤ i) (hj : i ≤ s*q) : mult r i=mult r (q-p) := by
  have hr : r∣l := ⟨s,hl.symm⟩
  have hd : s∣l := ⟨r,hl.symm.trans (mul_comm ..)⟩
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have hs₀ := Nat.pos_of_dvd_of_pos hd h.size
  have ht := Nat.sub_pos_of_lt h.order
  have hp := h.odd
  have hz : 0<p-1 := by omega
  have hs' : ¬2∣s := fun hh => ho (hh.trans hd)
  have hr' : ¬2∣r := fun hh => ho (hh.trans hr)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.flat_factors he ((mul_comm s r).trans hl) hr'
  apply squeeze (Nat.mul_pos hs₀ hz) hi hj
  · have hc := h.flat_left he ho (i:=p-1) le_rfl (by have := h.order;omega)
    apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hs₀ hz))
    rw [←mult_eq,←mul_assoc,hl,mult_eq,hc]
    rw [mult_eq s,h.odd_row he hd hs' le_rfl (by have := h.order;omega),←h₀,←h₁,←h₃,mul_assoc]
  · exact h₂.trans h₁
  have h₄ := h.width.1
  have h₅ := h.width.2
  have h₆ := OMA.A211384.prime_increment p hp h.left
  have h₇ : 2 ≤ mult s (q-p) := hs.trans (mult_lower ht s)
  have h₈ := Nat.mul_le_mul_right (a (p-1)) h₇
  have h₉ : V<a (p-1) := by
    rw [←h₄]
    have hw := h.grid_split he
    rw [hw.1]
    have hh := h.grid_gap.1.trans (increasing.id_le (q-p))
    have hv : 0<V := by rw [←h.quotients.2.1];exact h.size.trans (mult_lower h.right.pos _)
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<a (q-p)) hv
  rw [mult_eq s,mult_eq s,h.odd_row he hd hs' le_rfl (by have := h.order;omega),h₀,
      ←Nat.mul_sub,←mul_assoc,←h₁,←h₀,h₃]
  rw [Nat.mul_sub] at h₄ ⊢
  rw [←h₀] at h₈
  rw [h₆,mul_add,mul_one] at h₄
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.lift_odd
