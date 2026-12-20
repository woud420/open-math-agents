import A211384Track22FiniteJointLossTagWitness

/-!
# A second large greedy step on the opposite side sharing a prescribed cell power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_tag_hit (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : 0<b) (ht : IsPrime t)
    (hh : k+z.log2*b.factorization t<(requirement p q z).factorization t) :
    ∃ i, CornerIndex z i ∧ b.factorization t<(multiplier (p*i)).factorization t ∧
      k+b.factorization t<jointVal p q z t i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hr := requirement_pos hp' hq' hz
  have hd : 0<t^k := Nat.pow_pos (Nat.zero_lt_of_lt ht.large)
  have h₀ : (t^k).factorization t=k := by
    rw [joint_value_pow,Nat.Prime.factorization_self (prime_iff.mp ht),Nat.mul_one]
  have hv : t∣residual (requirement p q z) (t^k*b^z.log2) := by
    rw [(prime_iff.mp ht).dvd_iff_one_le_factorization
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) hr).ne',
      joint_value_residual hr (Nat.mul_pos hd (Nat.pow_pos hb)),
      joint_value_mul hd (Nat.pow_pos hb),h₀,joint_value_pow]
    omega
  obtain ⟨r,hr',ht'⟩ := rise_lcm_prime ht _ (Nat.dvd_trans hv (joint_tag_cover hp hq hz ha b (t^k)))
  have hg : JointTagPrivate p q z b (t^k) r t 1 {r} := by
    refine ⟨ht,by decide,by simpa using ht',?_⟩
    simp [Nat.ne_of_gt ht.large]
  obtain ⟨i,hi,_,_,hu,he⟩ := hg.witness hp hq hz hb hd
    (Finset.singleton_subset_iff.mpr hr') (Finset.mem_singleton_self _)
  rw [h₀] at he
  exact ⟨i,hi,hu,by omega⟩

theorem joint_tag_join (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (q*z)=modulus (q*z)) (hb : 0<b) (ht : IsPrime t)
    (hi : CornerIndex z i) (hh : k+z.log2*b.factorization t<jointVal p q z t i) :
    ∃ j, CornerIndex z j ∧ b.factorization t<(multiplier (q*j)).factorization t ∧
      k+b.factorization t<(cornerRaw p q z i j).factorization t := by
  have hu := joint_val_le hp hq hz hi (t:=t)
  let l := (requirement p q z).factorization t-jointVal p q z t i+k
  have h₁ : l+z.log2*b.factorization t<(requirement q p z).factorization t := by
    rw [need_symm q p];unfold l;omega
  obtain ⟨j,hj,hv,hh'⟩ := joint_tag_hit hq hp hz ha hb ht h₁
  refine ⟨j,hj,hv,?_⟩
  rw [joint_val_grid hp hq hz hi hj (by omega) (by omega)]
  unfold l at hh'
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_tag_hit
#print axioms A211384Rounding.joint_tag_join
