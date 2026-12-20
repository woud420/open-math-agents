import A211384Track22FiniteGreedyOriginSquareMass

/-!
# A direct strict increase with a large common divisor in the repeated case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_diagonal_dvd_both (hp : 0<p) (hi : 0< i) (z c b : Nat) :
    originDiagonal p z c b i∣residual (lossDiv p p i) (c*b) ∧
    originDiagonal p z c b i∣originExtra p z (originCancel p p z c) b i := by
  have hh := origin_level_pos hp hi z (originCancel p p z c)
  have hr := Nat.gcd_pos_of_pos_right (residual (lossDiv p p i) c) hh
  have hm : 0<lossDiv p p i := loss_pos hp hi
  rw [residual_cancel hm]
  exact ⟨corner_restrict hr (Nat.pos_of_dvd_of_pos (residual_dvd ..) hm)
    (Nat.gcd_dvd_left ..) (Nat.dvd_refl b),
    corner_restrict hr hh (Nat.gcd_dvd_right ..) (Nat.dvd_refl b)⟩

theorem Peak.origin_strict_loss (h : Peak p q z) (hi : CornerIndex z i)
    (hl : 1< i) (he : 1<x) (hd : x∣residual (lossDiv p q i) c) :
    Q p i<Q p (q*i) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hn := Nat.mul_lt_mul_of_pos_left hi.2.1 (Nat.mul_pos hp
    (Nat.zero_lt_of_lt h.pair.right.large))
  apply lt_of_le_of_ne (h.before _ _ _ h.pair hl hn)
  intro h₀
  have hw : lossDiv p q i=1 := rise_unit (q_pos hp hi.1) (by rw [h₀])
  have hv := Nat.dvd_trans hd (residual_dvd ..)
  rw [hw] at hv
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0<1) hv) he

theorem origin_factor_large (hy : 0<y) (hx : y<x^k) : 1<x := by
  by_contra! he
  have hv := Nat.pow_le_pow_left he k
  rw [Nat.one_pow] at hv
  omega

theorem origin_shallow_nonunit (hz : originRadius p s≤z)
    (hi : i∈originShallow p q z c b s) : 1< i := by
  have hv := (Finset.mem_filter.mp hi).2.2
  by_contra! hh
  apply Nat.not_lt_of_ge _ hv
  exact le_trans (Nat.mul_le_mul_left _ hh) (by rwa [Nat.mul_one])

end A211384Rounding
#print axioms A211384Rounding.origin_diagonal_dvd_both
#print axioms A211384Rounding.Peak.origin_strict_loss
#print axioms A211384Rounding.origin_shallow_nonunit
