import A211384Aligned20Even

/-!
# A flat row for every odd divisor of the smaller cofactor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem factor_row (h : l=s*r) (ht : 0<t) :
    mult l t = mult s (r*t) * mult r t := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
  rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,h,mul_assoc]

theorem row_at_right (h : Aligned n p q l V) (he : ¬Decrease n) (hr : r ∣ l) :
    mult r (q-1)=mult r (q-p) := by
  have ht := h.grid_gap.1
  have hl := h.grid_gap.2
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have hk : 0<l+1 := by omega
  obtain ⟨s,hs⟩ := hr
  rw [mul_comm] at hs
  have hs₀ := Nat.pos_of_mul_pos_left (show 0<r*s by rw [mul_comm,←hs];exact h.size)
  have h₀ := mono_product he hs₀ (ht.trans (Nat.le_mul_of_pos_left _ hr₀)) hk
    (by
      by_cases h₂ : 2∣s
      · right;have : 2∣l := by rw [hs];exact dvd_mul_of_dvd_left h₂ _
        omega
      exact .inl h₂)
    (by convert hl using 1;rw [hs];ring)
  have h₁ := h.quotients.2.2.2.1.trans (h.grid_split he).2.1.symm
  rw [factor_row hs (by have := h.order;omega : 0<q-1),factor_row hs (by omega),
    h.cofactor.2.1,mul_left_comm r] at h₁
  have h₂ := Nat.mul_le_mul_right (mult r (q-p)) h₀
  rw [←h₁] at h₂
  rw [h.cofactor.2.1]
  have h₃ := Nat.le_of_mul_le_mul_left h₂ (hs₀.trans_le (mult_lower
    (Nat.mul_pos hk (Nat.mul_pos hr₀ (by omega))) s))
  apply le_antisymm h₃
  apply mono_product he hr₀ ht hk
  · by_cases h₂ : 2 ∣ r
    · right;have : 2∣l := by rw [hs];exact dvd_mul_of_dvd_right h₂ _
      omega
    exact .inl h₂
  rw [mul_comm r]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd h.size
    (by rw [hs];exact dvd_mul_left ..)))).trans_lt hl

theorem odd_row (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : r∣l) (ho : ¬2∣r) (hi : p-1≤ i) (hj : i ≤q-1) :
    mult r i=mult r (q-p) := by
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have hr₁ := Nat.le_of_dvd h.size hr
  have h₁ := h.monotone hr₁ hi hj (by omega)
  rw [h.row_at_right he hr] at h₁
  apply le_antisymm h₁
  apply le_trans _ (h.monotone hr₁ le_rfl hi (by omega))
  rw [h.cofactor.1]
  exact mono_product he hr₀ h.grid_gap.1 h.size (.inl ho)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : r≤l+1))).trans_lt h.grid_gap.2)

theorem flat_left (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hi : p-1≤ i) (hj : i ≤q) : mult l i = V := by
  rcases lt_or_eq_of_le hj with hj|rfl
  · rw [h.odd_row he dvd_rfl ho hi (by omega),(h.grid_split he).2.1]
  exact h.quotients.2.1

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.row_at_right
#print axioms A211384Reflect19.Aligned.odd_row
#print axioms A211384Reflect19.Aligned.flat_left
