import A211384Track22FiniteJointLossValue

/-!
# Recovering the exponent of each earlier greedy multiplier by restricting one coordinate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_value_residual (hx : 0<x) (hy : 0<y) (t : Nat) :
    (residual x y).factorization t=x.factorization t-y.factorization t := by
  rw [residual,Nat.factorization_div (Nat.gcd_dvd_left ..),Finsupp.tsub_apply,
    Nat.factorization_gcd hx.ne' hy.ne',Finsupp.inf_apply]
  omega

theorem joint_value_lift (hp : IsPrime p) (hq : IsPrime q) (ht : IsPrime t) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hu : ∀ u, 0<u → u< i → u∣i → (cornerRaw p q z u j).factorization t≤k)
    (hv : k+b<(cornerRaw p q z i j).factorization t) :
    b<(multiplier (p*i)).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hh := requirement_pos hp' hq' hz
  obtain ⟨w,hw,hl,he⟩ := joint_value_cut hh ht k
  have hm : modulus (p*i)*a (q*j)∣w*cornerBase p q z := by
    apply corner_step_left hp hq.large hz hi.1 hi.2.2 hj.1 hj.2.2
    intro u hu' hlu hd
    have hx := hi.down hu' hlu hd
    have hy := corner_raw_need hp' hq' hz hx hj
    exact (corner_raw_spec hp' hq' hx hj).mp
      (he _ (Nat.pos_of_dvd_of_pos hy hh) hy (hu u hu' hlu hd))
  have hd : cornerRaw p q z i j∣multiplier (p*i)*w := by
    rw [corner_raw_spec hp' hq' hi hj,CornerCovered,←multiplier_eq (Nat.mul_pos hp' hi.1),
      Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ hm
  have hx := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hi hj) hh
  have hy := mul_pos_of_step (Nat.mul_pos hp' hi.1)
  have hr := joint_value_dvd hx (Nat.mul_pos hy hw) hd t
  rw [joint_value_mul hy hw] at hr
  omega

theorem joint_value_source (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (ht : IsPrime t) (hd : k<(requirement p q z).factorization t) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧ k<(cornerRaw p q z i j).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hh := requirement_pos hp' hq' hz
  obtain ⟨w,hw,hl,he⟩ := joint_value_cut hh ht k
  by_contra! hm
  apply Nat.not_le_of_gt hd
  apply le_trans _ hl
  apply joint_value_dvd hh hw
  refine corner_finish hp hq hz ha hb ?_
  intro i j hi hj
  have hy := corner_raw_need hp' hq' hz hi hj
  exact (corner_raw_spec hp' hq' hi hj).mp (he _ (Nat.pos_of_dvd_of_pos hy hh) hy (hm i j hi hj))

end A211384Rounding
#print axioms A211384Rounding.joint_value_residual
#print axioms A211384Rounding.joint_value_lift
#print axioms A211384Rounding.joint_value_source
