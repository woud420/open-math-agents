import A211384Track22FiniteJointLossPlenty

/-!
# Every prime block of the surplus has two smooth steps carrying explicit shares of its exponent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLeft (z k b t n : Nat) :=
  jointExp t b+jointPortion n (jointLimit z k+1)+1

def jointRight (z w t n : Nat) := jointExp t w+jointPortion n z.log2+1

def jointPart (z k b w t n : Nat) :=
  (n-1)/2+(jointLeft z k b t n+jointRight z w t n-1)

theorem joint_part_size (hz : 1<z) (ht : IsPrime t) (hn : 0<n) (b w k : Nat) :
    b<t^jointLeft z k b t n ∧ w<t^jointRight z w t n ∧
    n≤4*(jointLimit z k+1)*jointLeft z k b t n ∧
    n≤4*z.log2*jointRight z w t n ∧
    n≤2*jointPart z k b w t n ∧
    jointLeft z k b t n≤jointPart z k b w t n ∧
    jointRight z w t n≤jointPart z k b w t n := by
  have ht' := Nat.zero_lt_of_lt ht.large
  have hv : 0<z.log2 := (Nat.le_log2 (Nat.zero_lt_of_lt hz).ne').mpr (by omega)
  have hl := joint_portion_ge (by omega : 0<jointLimit z k+1) hn
  have hr := joint_portion_ge hv hn
  unfold jointPart jointLeft jointRight
  refine ⟨lt_of_lt_of_le (joint_exp_lt ht _) (Nat.pow_le_pow_right ht' (by omega)),
    lt_of_lt_of_le (joint_exp_lt ht _) (Nat.pow_le_pow_right ht' (by omega)),
    le_trans hl (Nat.mul_le_mul_left _ (by omega)),
    le_trans hr (Nat.mul_le_mul_left _ (by omega)),by omega,by omega,by omega⟩

theorem joint_allocation (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hg : JointScale p p z k b) (hw : 3≤w) (hc : 0<c)
    (ht : IsPrime t) (hn : 0<n) (he : t^n∣jointSurplus p q z k b w c u) :
    ∃ i j, CornerSupply p z b (t^jointLeft z k b t n) i ∧
      CornerSupply q z w (t^jointRight z w t n) j ∧
      jointLength (z/i)≤jointLimit z k ∧
      t^jointPart z k b w t n∣residual (cornerRaw p q z i j) (jointTax p q z c u 811008) := by
  obtain ⟨hh,hp₁,_,hk,_,_,hb₁⟩ := hg
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hd := Nat.mul_pos (joint_tax_pos (z:=z) (u:=u) (v:=811008) hp' hq' hc)
    (joint_budget_pos hp' hz')
  have hd' := Nat.pow_pos (Nat.zero_lt_of_lt ht.large) (n:=(n-1)/2)
  obtain ⟨i,j,h,hm⟩ := joint_surplus_min hp hq hz' hc ha hb ht hn he
  have hi := h.1
  have hj := h.2.1
  have hx := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz' hi hj)
    (requirement_pos hp' hq' hz')
  have hl := joint_one_depth hp hq hz hh hp₁ hk hi hj
    (joint_value_block hx hd (t:=t) (by have hv := h.2.2;rw [joint_value_mul hd hd'] at hv;omega))
  have hr : t^jointPart z k b w t n∣residual (cornerRaw p q z i j)
      (jointTax p q z c u 811008) := by
    have hu := joint_value_large hx (Nat.mul_pos hd hd') ht (h.amount hl)
    have hv := joint_carry hx hd hd' ht (Nat.succ_pos _) hu
    rw [Nat.factorization_pow_self (prime_iff.mp ht)] at hv
    apply Nat.dvd_trans _ (corner_restrict hx hx (Nat.dvd_refl _) (Nat.dvd_mul_right ..
      : jointTax p q z c u 811008∣jointTax p q z c u 811008*jointDepthCost p z))
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold jointPart jointLeft jointRight;omega)) hv
  have ho := Nat.dvd_trans hr (residual_dvd ..)
  obtain ⟨hl₁,hr₁,_,_,_,hl₂,hr₂⟩ := joint_part_size hz ht hn b w k
  exact ⟨i,j,corner_supply hp hq hz' hi hj hb₁ hl₁ (Nat.dvd_trans (Nat.pow_dvd_pow t hl₂) ho)
    (h.left hp hq ht hl hm),corner_supply hq hp hz' hj hi hw hr₁
      (by rw [corner_link_swap];exact Nat.dvd_trans (Nat.pow_dvd_pow t hr₂) ho)
      (h.right hp hq ht hm),hl,hr⟩

end A211384Rounding
#print axioms A211384Rounding.joint_part_size
#print axioms A211384Rounding.joint_allocation
