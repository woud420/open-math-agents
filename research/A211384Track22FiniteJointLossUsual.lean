import A211384Track22FiniteJointLossSurge

/-!
# Choosing arbitrarily large multiples of log z uniformly at bounded sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_scale_uniform (k d : Nat) (hk : 0<k) (hd : 0<d) :
    ∃ w, ∀ p q z, w≤z → 2*p+1≤2^k → 2*q+1≤2^k →
      JointScale p q z k (d*z.log2) := by
  let h := 400000000*k*d+72+8*(8*k)
  obtain ⟨l,hl⟩ : ∃ l : Nat,l=2^h := ⟨_,rfl⟩
  refine ⟨2^l+1,?_⟩
  intro p q z hz hp hq
  have hx : 0<l := by rw [hl];exact Nat.two_pow_pos _
  have hpos := Nat.two_pow_pos l
  have hu := Nat.lt_trans (Nat.two_pow_pos l) (show 2^l<z by omega)
  have hm : l≤jointLog z := (Nat.le_log2 (by omega : z-1≠0)).mpr (by omega)
  have hv : h≤jointBits z := by
    unfold jointBits
    rw [hl] at hm
    exact le_trans ((Nat.le_log2 (by omega : jointLog z≠0)).mpr hm) (Nat.le_succ _)
  have hh : 72≤jointBits z := by unfold h at hv;omega
  have h₁ : z.log2≤jointLog z+1 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le hu.ne') (joint_bits_lower (by omega) (by omega)).2.2.1)
  have h₂ : 3≤z.log2 := by
    apply (Nat.le_log2 hu.ne').mpr
    have h₃ : 3≤l := by
      rw [hl]
      have hg := Nat.lt_two_pow_self (n:=h)
      exact le_trans (by unfold h;omega : 3≤h+1) hg
    exact le_trans (Nat.pow_le_pow_right (by decide) h₃) (by omega)
  refine ⟨hh,hp,hq,hk,?_,?_,le_trans h₂ (Nat.le_mul_of_pos_left _ hd)⟩
  · have hh' := Nat.lt_two_pow_self (n:=jointBits z/8)
    unfold h at hv
    omega
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d
    (show z.log2≤2*jointLog z by omega)))
  rw [show 200000000*k*(d*(2*jointLog z))=jointLog z*(400000000*k*d) by ring]
  exact Nat.mul_le_mul_left _ (by unfold h at hv;omega)

def JointShared (p q z k b c : Nat) :=
  ∃ i j t n, CornerIndex z i ∧ CornerIndex z j ∧ IsPrime t ∧ 0<n ∧ b<t^n ∧
    t^n∣originJoint p q z c i j ∧ t^n∣residual (requirement p q z) c ∧
    CornerSupply p z b (t^n) i ∧ CornerSupply q z b (t^n) j ∧
    jointDepth z i j≤jointLimit z k

theorem joint_shared_uniform (k d : Nat) (hk : 0<k) (hd : 0<d) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k → 2*q+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c^4≤a (z-1) →
      JointShared p q z k (d*z.log2) c := by
  obtain ⟨w,hw⟩ := joint_scale_uniform k d hk hd
  refine ⟨w+27,?_⟩
  intro p q z c h hz hp hq hs hf hh
  exact h.joint_surge (by omega) hs hf hh (hw _ _ _ (by omega) hp hq)

end A211384Rounding
#print axioms A211384Rounding.joint_scale_uniform
#print axioms A211384Rounding.joint_shared_uniform
