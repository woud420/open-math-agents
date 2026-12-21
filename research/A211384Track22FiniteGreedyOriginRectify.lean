import A211384Track22FiniteGreedyOriginQuadResult

/-!
# Removing inherited upper contributions at the two exceptional deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originFull (z b : Nat) := originDamped 1 1 (Nat.lcmUpto b) z
def originBaseD (p z b i : Nat) := residual (originLeafD p b i) (originFull z b)
def originReduced (p q z b i : Nat) :=
  if p∣z/i then originLeafD q b i else if q∣z/i then Nat.lcm (originFull z b) (originLeafD p b i)
  else originLeafD (p*q) b i

theorem origin_full_pos (hz : 0<z) (b : Nat) : 0<originFull z b :=
  origin_damped_pos (by decide) hz

theorem origin_base_pos (hp : 0<p) (hi : 0< i) (z b : Nat) : 0<originBaseD p z b i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_damped_pos (by decide) (Nat.mul_pos hp hi))

theorem origin_leaf_point (hp : 0<p) (hi : 0< i) (b : Nat) : 0<originLeafD p b i :=
  origin_damped_pos (by decide) (Nat.mul_pos hp hi)

theorem origin_reduced_dvd (hp : 0<p) (hq : IsPrime q) (hi : CornerIndex z i) (hr : IsPrime (z/i)) (b : Nat) :
    originReduced p q z b i ∣ originLeafD (p*q) b i := by
  have hv := Nat.mul_pos (Nat.mul_pos hp (Nat.zero_lt_of_lt hq.large)) hi.1
  unfold originReduced
  split
  · exact origin_leaf_mono (Nat.mul_dvd_mul_right (Nat.dvd_mul_left ..) _) hv b
  split
  next hh =>
    apply Nat.lcm_dvd
    · apply origin_leaf_mono _ hv b
      have hu := (hr.factors _ hh).resolve_left (Nat.ne_of_gt hq.large)
      rw [Nat.mul_assoc,hu,hi.complement.2.2]
      exact Nat.dvd_mul_left ..
    exact origin_leaf_mono (Nat.mul_dvd_mul_right (Nat.dvd_mul_right ..) _) hv b
  exact Nat.dvd_refl _

theorem origin_reduced_pos (hp : 0<p) (hq : IsPrime q) (hi : CornerIndex z i) (hr : IsPrime (z/i)) (b : Nat) :
    0<originReduced p q z b i :=
  Nat.pos_of_dvd_of_pos (origin_reduced_dvd hp hq hi hr b) (origin_leaf_point (Nat.mul_pos hp (Nat.zero_lt_of_lt hq.large)) hi.1 b)

end A211384Rounding
#print axioms A211384Rounding.origin_reduced_pos
