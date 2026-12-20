import A211384Track22FiniteGreedyOriginJointSpill

/-!
# A repeated side sends a square root of every joint charge to one of its own earlier losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_cell_raw (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (hd : c∣d) (b : Nat) :
    originCell p q z d b (i,j)∣residual (cornerRaw p q z i j) (c*b) := by
  have ha := positive (Nat.mul_pos hp hi)
  have hh := positive (Nat.mul_pos hq hj)
  have hv : 0<cornerRaw p q z i j :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos ha hh)
  rw [residual_cancel hv]
  apply corner_restrict (origin_joint_pos hp hq hi hj)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hv) _ (Nat.dvd_refl b)
  exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (corner_restrict hv hv (Nat.dvd_refl _) hd)

theorem origin_cell_square (hp : 0<p) (hi : CornerIndex z i)
    (hj : CornerIndex z j) (hd : c∣d) (b : Nat) :
    originCell p p z d b (i,j)∣residual (lossDiv p p i) (c*b)*
      residual (lossDiv p p j) (c*b) := by
  have hx := positive (Nat.mul_pos hp hi.1)
  have hy := positive (Nat.mul_pos hp hj.1)
  have aux {u : Nat} (hu : CornerIndex z u) :
      residual (cornerRaw p p z u u) (c*b)∣residual (lossDiv p p u) (c*b) := by
    have hv := corner_earlier hp hp hu.1 hu.1 hu.1 hu.2.1 hu.2.2 (Nat.dvd_refl _) (Nat.dvd_refl _)
    have hm : 0<lossDiv p p u := loss_pos hp hu.1
    exact corner_restrict (Nat.pos_of_dvd_of_pos hv hm) hm hv (Nat.dvd_refl _)
  apply Nat.dvd_trans (origin_cell_raw hp hp hi.1 hj.1 hd b)
  apply Nat.dvd_trans _ (Nat.mul_dvd_mul (aux hi) (aux hj))
  unfold cornerRaw
  rw [←residual_cancel (Nat.mul_pos hx hy),←residual_cancel (Nat.mul_pos hx hx),
    ←residual_cancel (Nat.mul_pos hy hy)]
  exact Nat.dvd_trans (origin_product_lcm hx hy _) (Nat.lcm_dvd_mul ..)

theorem origin_sqrt_factor (hx : 0<x) (hd : x∣u*v) :
    ∃ w, x≤w^2 ∧ w∣x ∧ (w∣u ∨ w∣v) := by
  rcases le_total (residual x u) (Nat.gcd x u) with he|he
  · refine ⟨Nat.gcd x u,?_,Nat.gcd_dvd_left ..,.inl (Nat.gcd_dvd_right ..)⟩
    rw [Nat.pow_two]
    exact le_trans (residual_mul x u).symm.le (Nat.mul_le_mul_right _ he)
  refine ⟨residual x u,?_,residual_dvd ..,.inr ((residual_spec hx).mpr (by rwa [Nat.mul_comm]))⟩
  rw [Nat.pow_two]
  exact le_trans (residual_mul x u).symm.le (Nat.mul_le_mul_left _ he)

end A211384Rounding
#print axioms A211384Rounding.origin_cell_raw
#print axioms A211384Rounding.origin_cell_square
#print axioms A211384Rounding.origin_sqrt_factor
