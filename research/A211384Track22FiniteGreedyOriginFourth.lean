import A211384Track22FiniteGreedyOriginTail

/-!
# Fourth powers bound the cost of removing large prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_fourth (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hs : SmallFour z) (ho : 2<p) (hm : 0<m) (hk : 4*m≤k)
    (ht : z<(p^k+1)^(m+1)) : originTail p z k^4≤a (z-1) := by
  have he : ¬RungPack z p k (m-1+1) := by
    rw [Nat.sub_add_cancel hm]
    intro hl
    have hv : RungPanel z (p^k) (p^k) m := hl
    exact Nat.not_le_of_gt ht (hv.size (by omega))
  have hr := h.rung_rest_roots hp hz hn hs ho (by omega) he
  rw [Nat.sub_add_cancel hm] at hr
  have hx := origin_tail_pos (z:=z) (k:=k) (by omega : 0<p)
  have hy : originTail p z k^k≤a (z-1)^m := le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (positive (Nat.sqrt_pos.mpr (by omega : 0<z))))) hr
  by_contra! hv
  have hw := Nat.pow_lt_pow_left hv hm.ne'
  rw [←Nat.pow_mul] at hw
  exact Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_right hx hk) hy) hw

theorem origin_two_sides (hx : x^4≤z) (hy : y^4≤z) : (x*y)^2≤z := by
  by_contra! hv
  have h := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  rw [←Nat.pow_mul,Nat.mul_pow,pow_two z] at h
  exact Nat.not_lt_of_ge (Nat.mul_le_mul hx hy) h

theorem origin_two_cost (hx : x^4≤z) (hy : y^4≤z)
    (he : z<2*(b*(x*y))) : z<(2*b)^2 := by
  have hg := Nat.pow_lt_pow_left he (by decide : 2≠0)
  rw [←Nat.mul_assoc,Nat.mul_pow,pow_two z] at hg
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hg
    (Nat.mul_le_mul_left _ (origin_two_sides hx hy)))

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_fourth
#print axioms A211384Rounding.origin_two_sides
#print axioms A211384Rounding.origin_two_cost
