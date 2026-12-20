import A211384Track22FiniteJointLossDual

/-!
# The opposite side may be arbitrarily large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_unbounded (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hh : 72≤jointBits z)
    (ht : 30000*w*jointBits z≤jointLog z) :
    ((Nat.lcmUpto w)^z.log2)^4≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  obtain ⟨hx,_,hv,_⟩ := joint_bits_lower hz (by omega)
  have ha : z.log2≤jointLog z+1 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le (by omega : z≠0)) hv)
  have hb : (((Nat.lcmUpto w)^z.log2) ^ 4) ^ (352*jointBits z) ≤ a (z-1)^(352*jointBits z) := by
    apply le_trans _ ho
    apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (tie_lcm_limit w) _) _) _)
    rw [←Nat.pow_mul 2 (10*w),←Nat.pow_mul 2 _ 4,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ = 14080*w*jointBits z*z.log2 := by ring
      _ ≤ 15000*w*jointBits z*(2*jointLog z) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) (by omega)
      _ = 30000*w*jointBits z*jointLog z := by ring
      _ ≤ jointLog z^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ ht
  exact Nat.le_of_not_lt fun hw=>Nat.not_lt_of_ge hb
    (Nat.pow_lt_pow_left hw (by omega))

theorem Peak.joint_free (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b) (hw : 3≤w) (hc : 0<c) (ht : c^4≤a (z-1))
    (hu : 30000*w*jointBits z≤jointLog z) :
    JointDual p q z k b w c :=
  h.joint_dual hz hs hf hh hg hw hc ht (h.before.joint_unbounded h.base
    (Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.right.large))) hg.1 hu)

theorem joint_free_uniform (k d r : Nat) (hk : 0<k) (hd : 0<d) (hr : 3≤r) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c^4≤a (z-1) →
      JointDual p q z k (d*z.log2) r c := by
  obtain ⟨w,hw⟩ := joint_scale_uniform k d hk hd
  obtain ⟨u,hu⟩ := slot_root_power 1 (10*r*4)
  refine ⟨w+u+27,?_⟩
  intro p q z c h hz hp hs hf hh hc ht
  apply h.joint_dual (by omega) hs hf hh (hw _ _ _ (by omega) hp hp) hr hc ht
  have hv := hu _ z h.before (by omega) (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (tie_lcm_limit r) _) _)
  rw [←Nat.pow_mul 2 (10*r),Nat.mul_comm (10*r),Nat.pow_mul 2 z.log2,←Nat.pow_mul _ (10*r)]
  apply le_trans (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : z≠0)) _)
  exact le_trans (by omega : z^(10*r*4)≤a (Nat.sqrt z)) (term_mono
    (by have := Nat.sqrt_lt_self h.base;omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_unbounded
#print axioms A211384Rounding.Peak.joint_free
#print axioms A211384Rounding.joint_free_uniform
