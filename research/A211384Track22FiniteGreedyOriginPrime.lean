import A211384Track22FiniteGreedyOriginLocal

/-!
# One local contribution with the same retained prime at every prescribed row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_high_power (hx : 0<x) (ht : IsPrime t)
    (hy : ¬∃ k,0<k ∧ b<t^k ∧ t^k∣x) : ¬t∣residual x (Nat.lcmUpto b) := by
  intro he
  have hu := Nat.dvd_trans he (residual_dvd ..)
  exact hy (origin_shield_absent hx ht (by decide : 0<1)
    (origin_shield_intact hx ht (by rwa [Nat.pow_one]) he))

theorem origin_exclude_prime (hx : 0<x) (ht : IsPrime t)
    (hy : ¬∃ k,0<k ∧ b<t^k ∧ t^k∣x) :
    x∣Nat.lcmUpto b*residual x (Nat.lcmUpto b) ∧
      t.Coprime (residual x (Nat.lcmUpto b)) := by
  exact ⟨by rw [Nat.mul_comm];exact (residual_spec hx).mp (Nat.dvd_refl _),
    ht.coprime_of_not_dvd (origin_high_power hx ht hy)⟩

def originCharge (p q z d b u v : Nat) := residual (originJoint p q z d u v) (Nat.lcmUpto b)

def originBasket (p q z d b i : Nat) :=
  ∏ e∈(cornerPairs z).filter (fun e=>e.1∣i ∧ (p=q → e.2∣i)),
    originCharge p q z d b e.1 e.2

theorem origin_basket_div (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (q*z)=modulus (q*z)) (hi : CornerIndex z i) (d b : Nat) :
    originFoot p q z i∣(Nat.lcmUpto b*originBasket p q z d b i)^(2*z.log2-1)*d := by
  apply origin_inside_cap hp hq hz ha hi
  intro u v hu hv he
  rw [Nat.mul_comm]
  apply (residual_spec (origin_joint_pos (Nat.zero_lt_of_lt hp.large)
    (Nat.zero_lt_of_lt hq.large) hu.1 hv.1)).mp
  change originCharge p q z d b u v∣originBasket p q z d b i
  unfold originBasket
  apply Finset.dvd_prod_of_mem (a:=(u,v))
  exact Finset.mem_filter.mpr ⟨(corner_pairs_iff hz).mpr ⟨hu,hv⟩,he⟩

end A211384Rounding
#print axioms A211384Rounding.origin_high_power
#print axioms A211384Rounding.origin_exclude_prime
#print axioms A211384Rounding.origin_basket_div
