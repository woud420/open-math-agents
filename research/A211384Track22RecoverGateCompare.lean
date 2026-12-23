import A211384Track22RecoverGateBoth

/-!
# The combined bound is never larger than either individual bound
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem gate_mono (h : b ≤ c) : gate p i b ≤ gate p i c :=
  Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem nextBound_mono (h : b ≤ c) : nextBound n p i b ≤ nextBound n p i c :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (gate_mono h)) _)) _)

theorem bothBounds_compare (n p x b w : ℕ) :
    bothBounds n p x b w ≤ route n p x b w := by
  induction w with
  | zero => exact le_rfl
  | succ w ih =>
    rw [bothBounds,route,oneBound]
    exact (gate_le ..).trans ((min_le_left ..).trans (nextBound_mono ih))

theorem bothBounds_force (hp : 1 < p) (hx : 3 ≤ x) (hl : Q p x ≤ b)
    (hu : u ≤ Q p (x+w)) (hr : bothBounds n p x b w < u) : Earlier n := by
  by_contra he
  exact hr.not_ge (hu.trans (bothBounds_upper hp hx hl he w).1)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gate_mono
#print axioms A211384Rounding.LastFall.nextBound_mono
#print axioms A211384Rounding.LastFall.bothBounds_compare
#print axioms A211384Rounding.LastFall.bothBounds_force
