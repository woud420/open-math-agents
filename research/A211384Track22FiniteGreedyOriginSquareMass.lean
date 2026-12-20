import A211384Track22FiniteGreedyOriginSquareDebt

/-!
# A large earlier common divisor of the multiplier and ratio loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_diagonal_mass_pos (hp : 0<p) (hz : 0<z) (c b s : Nat) :
    0<originDiagonalMass p z c b s :=
  Finset.prod_pos (fun _ hi=>origin_diagonal_pos hp (origin_close_row hz hi).1 _ _ _)

theorem Peak.origin_diagonal_mass (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : OriginThinSide p p z c s) :
    a (z-1)<(originDiagonalMass p z c (originCommonPair z) s^2)^4 := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt h.base
  have ht := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')
  let b := originCommonPair z
  have hb : 0<b := Nat.lcmUpto_pos _
  have hs₁ := origin_square_debt hp hz' ht c b s
  have hs₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hb)
    (origin_diagonal_mass_pos hp' hz' c b s))) (Nat.mul_pos
      (origin_deep_pos hp' hz' _ _ _) hc)) hs₁
  have hs₃ := le_trans (corner_slot_limit hp.large hp.large hz') hs₂
  by_contra! h₀
  have hs₄ := joint_surge_room (h.before.origin_square_small hv h.base hu (by omega)) he
    (h.before.origin_deep_cost hp h.base hv hn ho) h₀
  apply Nat.not_lt_of_ge _ (lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 hs₃))
  apply le_trans _ hs₄
  rw [Nat.mul_pow]
  unfold b
  apply Nat.le_of_eq
  ac_rfl

theorem Peak.origin_diagonal_large (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : OriginThinSide p p z c s) :
    ∃ i∈originShallow p p z c (originCommonPair z) s,
      a (z-1)<originDiagonal p z c (originCommonPair z) i^(2*originExponent p s) := by
  by_contra! he'
  have h₁ := h.origin_diagonal_mass hz hs hf hh hn hu hc he ho
  rw [originDiagonalMass,←Finset.prod_pow] at h₁
  apply Nat.not_lt_of_ge (origin_product_capacity
    (OriginThin.near ho (by omega) (origin_radius p s)) (positive (by omega)) _) h₁
  intro i hi
  rw [←Nat.pow_mul]
  exact he' i hi

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_diagonal_mass
#print axioms A211384Rounding.Peak.origin_diagonal_large
