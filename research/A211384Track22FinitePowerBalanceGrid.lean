import A211384Track22FinitePowerBalanceDivisor

/-!
# Separation by the full earlier term times the common divisor

The zero case forces D to divide k. In particular k=1
forces an earlier unit step.
-/

namespace A211384Rounding.PowerLoss

variable {X Y F L H r k D v g u w : ℕ}

theorem separate (hu : g ∣ u) (hw : g ∣ w) (hne : u ≠ w) :
    u+g ≤ w ∨ w+g ≤ u := by
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hw hu)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hu hw)
  omega

theorem Opposite.grid (b : Opposite X Y F L H r k D v) (hk : g ∣ k) (hd : g ∣ D) :
    (H*D = k*(L-v*k) ∧ D ∣ k) ∨
    H*D*(D+k*F)+g*(k*X+D) ≤ k*(D*r+k) ∨
    k*(D*r+k)+g*(k*X+D) ≤ H*D*(D+k*F) := by
  by_cases he : H*D = k*(L-v*k)
  · exact .inl ⟨he,b.coprime.dvd_of_dvd_mul_right (he ▸ Nat.dvd_mul_left D H)⟩
  have hu := Nat.dvd_trans hd (Nat.dvd_mul_left D H)
  have hw := Nat.dvd_trans hk (Nat.dvd_mul_right k (L-v*k))
  have h := b.cross
  rw [Nat.mul_comm g]
  rcases separate hu hw he with hh|hh
  · have ht := Nat.mul_le_mul_left (k*X+D) hh
    rw [Nat.mul_add] at ht
    omega
  have ht := Nat.mul_le_mul_left (k*X+D) hh
  rw [Nat.mul_add] at ht
  omega

theorem Opposite.near (b : Opposite X Y F L H r k D v) (hk : g ∣ k) (hd : g ∣ D)
    (hu : H*D*(D+k*F) < k*(D*r+k)+g*(k*X+D))
    (hl : k*(D*r+k) < H*D*(D+k*F)+g*(k*X+D)) :
    D ∣ k := by
  rcases b.grid hk hd with he|he|he
  · exact he.2
  · exact (not_le.mpr hl he).elim
  exact (not_le.mpr hu he).elim

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.Opposite.grid
