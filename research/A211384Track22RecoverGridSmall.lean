import A211384Track22RecoverGridPitch

/-!
# The exact final modulus for three small odd factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem small_binary_pitch (hp : q.Prime) (hq : 3 ≤ q)
    (hr : r = 3 ∨ r = 5 ∨ r = 7) :
    K 2 (r*q) = residual (Q 2 q) (Q r q) := by
  have hp' : IsPrime r := by
    apply prime_iff.mpr
    rcases hr with rfl|rfl|rfl <;> decide
  refine paired_pitch (prime_iff.mpr Nat.prime_two) hp' (prime_iff.mpr hp) ?_ ?_
  · have hu : Q 2 r = 3 := by
      unfold Q
      rcases hr with rfl|rfl|rfl <;> decide +kernel
    rw [hu]
    exact (odd_prime_binary hp hq).2
  rcases hr with rfl|rfl|rfl <;> decide +kernel

theorem small_binary_step (hp : q.Prime) (hq : 3 ≤ q)
    (hr : r = 3 ∨ r = 5 ∨ r = 7) :
    residual (Q 2 q) (Q r q) ∣ Q 2 (r*q) ∧
    K 2 (r*q) ∣ Q 2 q ∧
    a (2*(r*q)) ≤ a (2*(r*q)-1)+Q 2 q*a (r*q) := by
  have hh := small_binary_pitch hp hq hr
  have hv : 3 ≤ r*q := by rcases hr with rfl|rfl|rfl <;> omega
  have ht : K 2 (r*q) ∣ Q 2 q := hh ▸ residual_dvd _ _
  refine ⟨hh ▸ pitch_dvd (by decide : 1 < 2) hv,ht,?_⟩
  have hl := Nat.le_of_dvd (q_pos (by decide : 0 < 2) hp.pos) ht
  have hm := Nat.mul_le_mul_right (a (r*q)) hl
  rw [pitch (by decide) (by omega)] at hm
  exact (step_le (by omega : 3 ≤ 2*(r*q))).trans (Nat.add_le_add_left hm _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.small_binary_pitch
#print axioms A211384Rounding.LastFall.small_binary_step
