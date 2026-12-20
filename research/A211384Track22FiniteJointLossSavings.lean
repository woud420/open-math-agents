import A211384Track22FiniteJointLossRoute

/-!
# The cost of excluding bounded prime powers on the shortened chains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLimit (z k : Nat) := (10000*k*jointLog z)/(jointBits z^2)

theorem joint_cap_depth (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (hh : 72≤jointBits z) (ha : 2*p+1≤2^k) (hb : 2*q+1≤2^k) (hk : 0<k)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hn : ¬cornerRaw p q z i j∣c*(jointDepthCost p z*jointDepthCost q z)) :
    jointDepth z i j≤jointLimit z k := by
  obtain ⟨hu,hv⟩ := corner_rest_independent hp.large hq.large (by omega : 0<z) hi hj
    (show ¬cornerRaw p q z i j∣jointDepthCost p z*jointDepthCost q z from
      fun hd=>hn (Nat.dvd_mul_left_of_dvd hd c))
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0<jointBits z))).mpr
  rw [Nat.mul_comm,jointDepth,Nat.mul_add]
  have h₁ := joint_depth hp hz hh ha hk hu
  have h₂ := joint_depth hq hz hh hb hk hv
  exact le_trans (Nat.add_le_add h₁ h₂) (by ring_nf;exact le_rfl)

theorem joint_limit_le (hz : 1<z) (hh : 72≤jointBits z) (hk : 0<k) :
    (jointLimit z k+1)*jointBits z^2≤10001*k*jointLog z := by
  have hl := (joint_bits_lower hz (by omega)).2.1
  have h₁ : jointBits z^2≤jointLog z := by
    apply le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    apply le_trans (joint_bits_square (by omega))
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hl
  have h₂ := le_trans h₁ (Nat.le_mul_of_pos_left _ hk)
  rw [Nat.succ_mul]
  exact le_trans (Nat.add_le_add (Nat.div_mul_le_self (10000*k*jointLog z) _) h₂)
    (by ring_nf;exact le_rfl)

theorem joint_limit_bill {l h : Nat}
    (hb : 0<b) (hh : 0<h) (hw : (m+1)*h^2≤10001*k*l)
    (ht : 200000000*k*b≤l*h) :
    ((2*(Nat.lcmUpto b)^(m+1))^4)^(352*h)≤2^(l^2) := by
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (tie_lcm_limit b) _)) _) _)
  rw [←Nat.pow_mul 2 (10*b),←Nat.pow_succ',←Nat.pow_mul 2 _ 4,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hy : (10*b*(m+1)+1)*4≤44*b*(m+1) := by
    have hh' : 0<b*(m+1) := Nat.mul_pos hb (Nat.succ_pos _)
    rw [Nat.mul_assoc, Nat.mul_assoc 44]
    omega
  apply Nat.le_of_mul_le_mul_right _ hh
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy))
  calc
    _ = 15488*b*((m+1)*h^2) := by ring
    _ ≤ 15488*b*(10001*k*l) := Nat.mul_le_mul_left _ hw
    _ = 154895488*k*b*l := by ring
    _ ≤ 200000000*k*b*l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))
    _ ≤ l*h*l := Nat.mul_le_mul_right _ ht
    _ = l^2*h := by ring

theorem Prior.joint_savings (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hh : 72≤jointBits z) (hk : 0<k) (hb : 0<b)
    (ht : 200000000*k*b≤jointLog z*jointBits z) :
    (2*(Nat.lcmUpto b)^(jointLimit z k+1))^4≤a (z-1) := by
  have he := joint_limit_bill hb (by omega : 0<jointBits z) (joint_limit_le hz hh hk) ht
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  exact Nat.le_of_not_lt fun hw=>Nat.not_lt_of_ge (le_trans he ho)
    (Nat.pow_lt_pow_left hw (by omega))

end A211384Rounding
#print axioms A211384Rounding.joint_cap_depth
#print axioms A211384Rounding.joint_limit_le
#print axioms A211384Rounding.joint_limit_bill
#print axioms A211384Rounding.Prior.joint_savings
