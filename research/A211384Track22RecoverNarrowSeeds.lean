import A211384Track22RecoverNarrowPair

/-!
# Certified rational scales with enough growth for the semiprime endpoints
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem seed_five : 7*a 37 ≤ a 58 := by
  rw [←table_sound 37 (by decide) (by decide),←table_sound 58 (by decide) (by decide)]
  decide +kernel

theorem seed_seven : 13*a 48 ≤ a 84 := by
  rw [←table_sound 48 (by decide) (by decide),←table_sound 84 (by decide) (by decide)]
  decide +kernel

theorem seed_three : 4*a 115 ≤ a 140 := by
  rw [←table_sound 115 (by decide) (by decide),←table_sound 140 (by decide) (by decide)]
  decide +kernel

theorem seed_small : 7*a 13 ≤ a 22 := by
  rw [←table_sound 13 (by decide) (by decide),←table_sound 22 (by decide) (by decide)]
  decide +kernel

theorem FirstTilt.shrink_five (h : FirstTilt n z (2*z) (5*q))
    (hy : 3*z < 5*q) (hp : q.Prime) (hq : 540 ≤ q) :
    Shrink 37 58 q ∨ Shrink 37 58 (2*z) := by
  have hm : modulus (5*q) ≤ 7*a q :=
    semi_mod (prime_iff.mpr (by decide : Nat.Prime 5)) (prime_iff.mpr hp)
  have hl := h.semi_binary hy (by decide : Nat.Prime 5) hp hq rfl
  exact h.two_intervals hy (by omega) hm seed_five (by decide) le_rfl (by omega)

theorem FirstTilt.shrink_seven (h : FirstTilt n z (2*z) (7*q))
    (hy : 3*z < 7*q) (hp : q.Prime) (hq : 540 ≤ q) :
    z < 2*q ∧ 7*q < 4*z ∧ Shrink 48 84 q ∧ Shrink 48 84 (2*z) := by
  have hm : modulus (7*q) ≤ 13*a q :=
    semi_mod (prime_iff.mpr (by decide : Nat.Prime 7)) (prime_iff.mpr hp)
  have hl := h.semi_binary hy (by decide : Nat.Prime 7) hp hq rfl
  obtain ⟨hu,hv⟩ := h.low_box hy (by omega : 150 ≤ q) (by omega) hm (by decide)
  obtain ⟨h₁,h₂,_⟩ := h.dual_low hy (by omega) hm
  have hd := (h.loss_cost hy).1
  exact ⟨hu,hv,shrink_at seed_seven ((Nat.le_mul_of_pos_left _ hd).trans_lt h₁)
      (by decide) (by omega),
    shrink_at seed_seven ((Nat.le_mul_of_pos_left _ hd).trans_lt h₂)
      (by decide) (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.seed_five
#print axioms A211384Rounding.LastFall.seed_seven
#print axioms A211384Rounding.LastFall.seed_three
#print axioms A211384Rounding.LastFall.seed_small
#print axioms A211384Rounding.LastFall.FirstTilt.shrink_five
#print axioms A211384Rounding.LastFall.FirstTilt.shrink_seven
