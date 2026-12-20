import A211384Track22FiniteJointLossCharge

/-!
# The valuation in each supported cell is the sum of the two levels above the threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointVal (p q z t i : Nat) :=
  (residual (a (p*i)) (jointFoot p q z)).factorization t

theorem joint_val_le (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hi : CornerIndex z i) :
    jointVal p q z t i≤(requirement p q z).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have h₁ := positive (Nat.mul_pos hp' hi.1)
  rw [←joint_base_top hp hq hz]
  have h₂ := positive (Nat.mul_pos hp' hz)
  exact joint_value_dvd (Nat.pos_of_dvd_of_pos (residual_dvd ..) h₁)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) h₂)
    (corner_strip_pair h₂ h₁ (divides (Nat.mul_dvd_mul_left _ hi.2.2))) _

theorem joint_val_rw (hp : 1<p) (hq : 0<q) (hz : 0<z) (hi : 0< i)
    (ht : 0<jointVal p q z t i) :
    (a (p*i)).factorization t=jointVal p q z t i+(jointFoot p q z).factorization t := by
  unfold jointVal at *
  rw [joint_value_residual (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp) hi))
    (joint_base_pos hp hq hz)] at ht ⊢
  omega

theorem joint_base_val (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hn : 0<(requirement p q z).factorization t) :
    (cornerBase p q z).factorization t=(jointFoot p q z).factorization t+
      (jointFoot q p z).factorization t+(requirement p q z).factorization t := by
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu : jointVal q p z t z=(requirement p q z).factorization t := by
    rw [jointVal,joint_base_top hq hp hz,need_symm q p]
  rw [←joint_base_mul hp.large hq' hz,joint_value_mul (joint_base_pos hp.large hq' hz)
    (positive (Nat.mul_pos hq' hz)),joint_val_rw hq.large (Nat.zero_lt_of_lt hp.large)
      hz hz (by rw [hu];exact hn),hu]
  omega

theorem joint_val_grid (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (h₁ : 0<jointVal p q z t i) (h₂ : 0<jointVal q p z t j) :
    (cornerRaw p q z i j).factorization t=jointVal p q z t i+jointVal q p z t j-
      (requirement p q z).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have ha := positive (Nat.mul_pos hp' hi.1)
  have hb := positive (Nat.mul_pos hq' hj.1)
  have hc : 0<cornerBase p q z := Nat.mul_pos (positive hz) (modulus_pos _)
  have hu := joint_base_val hp hq hz (lt_of_lt_of_le h₁ (joint_val_le hp hq hz hi))
  change (residual _ (cornerBase ..)).factorization t=_
  rw [joint_value_residual (Nat.mul_pos ha hb) hc,joint_value_mul ha hb,hu,
    joint_val_rw hp.large hq' hz hi.1 h₁,joint_val_rw hq.large hp' hz hj.1 h₂]
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_val_le
#print axioms A211384Rounding.joint_val_rw
#print axioms A211384Rounding.joint_base_val
#print axioms A211384Rounding.joint_val_grid
