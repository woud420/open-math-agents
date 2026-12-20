import A211384Track22FiniteJointLossLift

/-!
# An asymmetric budget for the exponents of one prime at two greedy steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_value_large (hx : 0<x) (hy : 0<y) (ht : IsPrime t)
    (hh : y.factorization t+b<x.factorization t) :
    t^(b+1)∣residual x y := by
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd x y) hx
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hv.ne',joint_value_residual hx hy]
  omega

theorem joint_value_block (hx : 0<x) (hy : 0<y)
    (hh : y.factorization t<x.factorization t) :
    ¬x∣y := fun hd=>Nat.not_le_of_gt hh (joint_value_dvd hx hy hd t)

theorem joint_one_depth (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (hh : 72≤jointBits z) (ha : 2*p+1≤2^k) (hk : 0<k)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hn : ¬cornerRaw p q z i j∣c*jointDepthCost p z) :
    jointLength (z/i)≤jointLimit z k := by
  rw [Nat.mul_comm c] at hn
  obtain ⟨hu,_⟩ := corner_rest_independent hp.large hq.large (by omega : 0<z) hi hj hn
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0<jointBits z))).mpr
  rw [Nat.mul_comm]
  exact le_trans (joint_depth hp hz hh ha hk hu)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

def JointSlope (p q z k b w d t i j : Nat) :=
  CornerIndex z i ∧ CornerIndex z j ∧
  d.factorization t+(k+1-jointLength (z/i))*b+(j.log2+1)*w<
    (cornerRaw p q z i j).factorization t

theorem joint_value_min (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ht : IsPrime t) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hc : d.factorization t+(k+1)*b+z.log2*w<(requirement p q z).factorization t) :
    ∃ i j, JointSlope p q z k b w d t i j ∧
      ∀ u v, u+v< i+j → ¬JointSlope p q z k b w d t u v := by
  have he : ∃ n, ∃ i j, i+j=n ∧ JointSlope p q z k b w d t i j := by
    obtain ⟨i,j,hi,hj,hh⟩ := joint_value_source hp hq hz ha hb ht hc
    refine ⟨i+j,i,j,rfl,hi,hj,lt_of_le_of_lt ?_ hh⟩
    have hv := tie_log_drop hj.1 hj.2.1 hj.2.2
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      (Nat.mul_le_mul_right _ hv)
  obtain ⟨_,⟨i,j,rfl,hh⟩,hm⟩ := least_of_exists he
  exact ⟨i,j,hh,fun u v hu hv=>hm _ hu ⟨u,v,rfl,hv⟩⟩

end A211384Rounding
#print axioms A211384Rounding.joint_value_large
#print axioms A211384Rounding.joint_value_block
#print axioms A211384Rounding.joint_one_depth
#print axioms A211384Rounding.joint_value_min
