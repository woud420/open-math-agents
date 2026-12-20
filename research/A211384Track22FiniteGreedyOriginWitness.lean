import A211384Track22FiniteGreedyOriginPrime

/-!
# A witness for every prime in the surviving part of each private charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_dvd_product {α : Type} {s : Finset α} {f : α→Nat}
    (ht : IsPrime t) (hh : t∣∏ i∈s,f i) : ∃ i∈s,t∣f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hh
    exact False.elim (Nat.ne_of_gt ht.large (Nat.eq_one_of_dvd_one hh))
  | @insert i s hn ih =>
    rw [Finset.prod_insert hn] at hh
    rcases (prime_iff.mp ht).dvd_mul.mp hh with hg|hg
    · exact ⟨i,Finset.mem_insert_self ..,hg⟩
    obtain ⟨j,hj,hv⟩ := ih hg
    exact ⟨j,Finset.mem_insert_of_mem hj,hv⟩

def originCutoff (z b : Nat) := Nat.lcmUpto b^(2*z.log2-1)

theorem origin_witness (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (q*z)=modulus (q*z)) (hi : CornerIndex z i)
    (ht : IsPrime t) (hh : t∣residual (originFoot p q z i) (originCutoff z b*d)) :
    ∃ u v w, CornerIndex z u ∧ CornerIndex z v ∧ OriginInside p q i u v ∧
      0<w ∧ b<t^w ∧ t^w∣originJoint p q z d u v := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have he := origin_basket_div hp hq hz ha hi d b
  rw [Nat.mul_pow,Nat.mul_comm ((Nat.lcmUpto b)^_),Nat.mul_assoc] at he
  have hd := (prime_iff.mp ht).dvd_of_dvd_pow (Nat.dvd_trans hh
    ((residual_spec (origin_foot_pos hp' hq' hz hi.1)).mpr he))
  unfold originBasket at hd
  obtain ⟨⟨u,v⟩,he,hv⟩ := origin_dvd_product ht hd
  obtain ⟨he,h'⟩ := Finset.mem_filter.mp he
  obtain ⟨hu,hv'⟩ := (corner_pairs_iff hz).mp he
  obtain ⟨s,hs,hh,h₁⟩ := of_not_not (fun h=>origin_high_power
    (origin_joint_pos hp' hq' hu.1 hv'.1) ht (b:=b) h hv)
  exact ⟨u,v,s,hu,hv',h',hs,hh,h₁⟩

end A211384Rounding
#print axioms A211384Rounding.origin_dvd_product
#print axioms A211384Rounding.origin_witness
