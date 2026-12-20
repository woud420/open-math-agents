import A211384Track22FiniteJointLossMixed

/-!
# The same charge estimate for bases with only two distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_mixed_table (h : Prior n) (hp : IsPrime p)
    (hs : JointMixed x) (hn : x≤n) :
    spanTable p x ≤ a (x-1)^spanLength x := by
  rw [spanTable,spanLength,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro r hr
  unfold spanColumn
  have he : a (x-1)^spanLadder x r=∏ _∈Finset.range (spanLadder x r),a (x-1) := by
    rw [Finset.prod_const,Finset.card_range]
  rw [he]
  apply Finset.prod_le_prod'
  intro j hj
  have hi := hs.level hr (Finset.mem_range.mp hj)
  have hd := span_level_dvd hr (Finset.mem_range.mp hj)
  apply h.span_repeat_strict hp hi _ hn
  apply Nat.le_trans (Nat.mul_le_mul_right _ (span_level_steps hp.large hr))
  rw [Nat.mul_div_cancel' hd]

theorem Prior.joint_mixed_reserve (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : JointMixed x) (hn : x≤n) (t : Nat) :
    spanReserve p x t^t ≤ a (x-1) := by
  have h₁ : spanReserve p x t^(spanLength x*t) ≤ a (x-1)^spanLength x :=
    Nat.le_trans (Nat.le_of_dvd (span_table_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hx))
      (tie_root_charge (span_table_pos (Nat.zero_lt_of_lt hp.large)
        (Nat.zero_lt_of_lt hx)) (spanLength x*t)).2)
          (h.joint_mixed_table hp hs hn)
  rw [Nat.mul_comm,Nat.pow_mul] at h₁
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge h₁ (Nat.pow_lt_pow_left he
    (span_length_bound hx).1.ne')

theorem Prior.joint_mixed_tiny (h : Prior n) (hp : IsPrime p) (hs : JointMixed z)
    (hz : 1<z) (hn : z≤n) (ht : (2*p+1)^(8*2^v)≤2^(2^m)) :
    jointTiny p z m v^8≤a (z-1) := by
  have hw : (jointTinySet z m v).card≤2^v := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show jointTinySet z m v⊆Finset.range (2^v) from
        fun _ hr=>Finset.mem_range.mpr (joint_tiny_mem hr).2.1)
  have hh : jointTiny p z m v^(8*2^v)≤a (z-1)^(2^v) := by
    apply le_trans _ (Nat.pow_le_pow_right (positive (by omega)) hw)
    rw [jointTiny,←Finset.prod_pow,←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hr,_,hl⟩ := joint_tiny_mem hr
    apply h.span_repeat_strict hp (hs.level hr hl) _ hn
    have hu : (2*p+1)^(8*2^v)≤spanLevel r m :=
      le_trans ht (Nat.pow_le_pow_left (Nat.mem_primeFactors.mp hr).1.two_le _)
    apply le_trans (Nat.mul_le_mul_right _ hu)
    rw [Nat.mul_div_cancel' (span_level_dvd hr hl)]
  rw [Nat.pow_mul] at hh
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left he (Nat.two_pow_pos v).ne')

theorem Prior.joint_mixed_budget (h : Prior n) (hp : IsPrime p) (hs : JointMixed z)
    (hz : 1<z) (hn : z≤n)
    (ht : 2*p+1≤2^k) (hk : 8*k≤2^(jointBits z/8)) :
    jointDepthCost p z^4≤a (z-1) := by
  let v := jointBits z/8
  have h₁ : (2*p+1)^(8*2^v)≤2^(2^(2*v)) := by
    apply le_trans (Nat.pow_le_pow_left ht _)
    rw [←Nat.pow_mul,two_mul v,Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [←Nat.mul_assoc,Nat.mul_comm k]
    exact Nat.mul_le_mul_right _ hk
  have h₂ := h.joint_mixed_tiny hp hs hz hn h₁
  have h₃ := h.joint_mixed_reserve hp hz hs hn 8
  by_contra! he
  have h₄ := Nat.pow_lt_pow_left he (by decide : 2≠0)
  change a (z-1)^2<((jointTiny p z (2*v) v*spanReserve p z 8)^4)^2 at h₄
  rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two (a _)] at h₄
  exact Nat.not_lt_of_ge (Nat.mul_le_mul h₂ h₃) h₄

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mixed_table
#print axioms A211384Rounding.Prior.joint_mixed_reserve
#print axioms A211384Rounding.Prior.joint_mixed_tiny
#print axioms A211384Rounding.Prior.joint_mixed_budget
