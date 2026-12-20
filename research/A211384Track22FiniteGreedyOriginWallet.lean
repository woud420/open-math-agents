import A211384Track22FiniteGreedyOriginPocket

/-!
# The remaining grid uses only small components on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originWallet (p q z c s : Nat) :=
  c*(originPurse p z (originCancel p q z c) (originRadius p s)*
    originPurse q z (originCancel q p z c) (originRadius q s))

def originGrid (p q z s : Nat) :=
  originLayer z (originRadius p s) ×ˢ originLayer z (originRadius q s)

theorem origin_grid_row (hz : 0<z) (hw : (i,j)∈originGrid p q z s) :
    CornerIndex z i ∧ CornerIndex z j :=
  ⟨origin_layer_row hz (Finset.mem_product.mp hw).1,
    origin_layer_row hz (Finset.mem_product.mp hw).2⟩

theorem origin_purse_clears (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hh : originPurse p z (originCancel p q z c) k*c∣d)
    (he : i∉originLayer z k) (b : Nat) :
    originJoint p q z d i j∣b := by
  apply Nat.dvd_trans (origin_joint_side hp hq hz hi hj (Nat.dvd_refl d))
  apply origin_piece_zero (by omega) hi.1
  apply Nat.dvd_trans (origin_purse_covers (by omega) hz hi he (originCancel p q z c))
  change originPurse _ _ _ _*(a z*(K p (q*z)*c))∣a z*(K p (q*z)*d)
  rw [Nat.mul_left_comm (originPurse ..),Nat.mul_left_comm (originPurse ..)]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hh)

theorem origin_grid_paid (hp : 1<p) (hq : 1<q) (hz : 0<z) (c b s : Nat) :
    OriginPaid p q z (originWallet p q z c s) b (originGrid p q z s)
      (originCell p q z (originWallet p q z c s) b) := by
  intro i j hi hj
  split
  · rw [Nat.mul_comm]
    exact (residual_spec (origin_joint_pos (by omega : 0<p) (by omega : 0<q) hi.1 hj.1)).mp
      (Nat.dvd_refl _)
  rename_i hv
  rw [Nat.mul_one]
  by_cases he : i∈originLayer z (originRadius p s)
  · rw [origin_joint_swap]
    apply origin_purse_clears hq (by omega) hz hj hi (c:=c) (k:=originRadius q s)
    · rw [Nat.mul_comm _ c]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
    exact fun hh=>hv (Finset.mem_product.mpr ⟨he,hh⟩)
  apply origin_purse_clears hp (by omega) hz hi hj (c:=c) _ he
  rw [Nat.mul_comm _ c]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right ..)

end A211384Rounding
#print axioms A211384Rounding.origin_grid_paid
