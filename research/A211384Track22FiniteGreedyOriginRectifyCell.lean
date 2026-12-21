import A211384Track22FiniteGreedyOriginRectify

/-!
# One-sided row comparison including exact treatment of the two exceptional prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_rect_exact (hp : IsPrime p) (hq : IsPrime q) (hi : CornerIndex z i)
    (hr : IsPrime (z/i)) (he : p∣z/i ∨ q∣z/i) (b : Nat) :
    originBaseD p z b i*originLeafD q b i=originReduced p q z b i := by
  have hx := Nat.lt_trans hi.1 hi.2.1
  have hp' := Nat.zero_lt_of_lt hp.large
  unfold originReduced originBaseD
  by_cases hh : p∣z/i
  · rw [if_pos hh]
    have hv := (hr.factors _ hh).resolve_left (Nat.ne_of_gt hp.large)
    have ht : originLeafD p b i = originFull z b := by
      unfold originLeafD originFull
      rw [hv,hi.complement.2.2]
    rw [ht]
    simp [residual,Nat.div_self (origin_full_pos hx b)]
  have hh' := he.resolve_left hh
  have hv := (hr.factors _ hh').resolve_left (Nat.ne_of_gt hq.large)
  have ht : originLeafD q b i = originFull z b := by
    unfold originLeafD originFull
    rw [hv,hi.complement.2.2]
  rw [if_neg hh,if_pos hh',ht,rise_residual_lcm (origin_leaf_point hp' hi.1 b),Nat.lcm_comm]

theorem origin_base_cover (hp : 0<p) (hi : CornerIndex z i) (b : Nat) :
    originBaseD p z b i ∣ cofaceFree p z i*originQuadD b z := by
  have hz := Nat.lt_trans hi.1 hi.2.1
  have hx : a z ∣ originFull z b * originQuadD b z := by
    have hu := origin_quad_damped (by decide : 0<1) hz (by rw [Nat.one_mul] : 1*z≤z) b
    simpa [originLeaf,originLeafD,originFull] using hu
  rw [originBaseD,residual_spec (origin_leaf_point hp hi.1 b),Nat.mul_assoc,Nat.mul_comm (originQuadD b z)]
  exact Nat.dvd_trans (origin_leaf_dvd hp hi.1) (Nat.dvd_trans
    ((residual_spec (positive (Nat.mul_pos hp hi.1))).mp (Nat.dvd_refl _))
    (Nat.mul_dvd_mul_left _ hx))

theorem Peak.origin_rect_cell (h : Peak p q z) (hn : ¬Nat.Prime z)
    (hi : i∈primeRows z) (b : Nat) :
    originBaseD p z b i*originLeafD q b i ≤
      (originQuadD b (p*q*z)*originQuadD b z)*originReduced p q z b i := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hv := (prime_rows_iff hz).mp hi
  by_cases he : p∣z/i ∨ q∣z/i
  · rw [origin_rect_exact h.pair.left h.pair.right hv.1 hv.2 he b]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (origin_quad_positive ..) (origin_quad_positive ..))
  have hx := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hv
  have hu := h.before p q i h.pair hx (Nat.mul_lt_mul_of_pos_left hv.1.2.1 (Nat.mul_pos hp hq))
  have hh : cofaceFree p z i∣Q p i := by
    rw [←hv.1.complement.2.2,coface_free_eq hp hv.1.1]
    exact residual_dvd ..
  have ha := Nat.le_of_dvd (Nat.mul_pos (q_pos hp hv.1.1) (origin_quad_positive b z))
    (Nat.dvd_trans (origin_base_cover hp hv.1 b) (Nat.mul_dvd_mul_right hh _))
  have hw := Nat.mul_le_mul (le_trans ha (Nat.mul_le_mul_right _ hu))
    (Nat.le_of_dvd (positive (Nat.mul_pos hq hv.1.1)) (origin_leaf_dvd (b:=b) hq hv.1.1))
  rw [originReduced,if_neg (not_or.mp he).1,if_neg (not_or.mp he).2]
  rw [Nat.mul_right_comm,quot,←Nat.mul_assoc] at hw
  apply le_trans hw
  convert Nat.mul_le_mul_right (originQuadD b z)
    (origin_quad_lower (Nat.mul_pos hp hq) hv.1 b) using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_rect_cell
