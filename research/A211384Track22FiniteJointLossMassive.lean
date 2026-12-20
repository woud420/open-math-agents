import A211384Track22FiniteJointLossMass

/-!
# A fixed fraction of the logarithmic size is carried by one simultaneous divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_massive (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hc : 0<c) :
    ∃ d, JointMass p q z k b (jointOther z) c u 405504 d ∧
      a (z-1)<(c*d*z^u*z^u)^32 := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  obtain ⟨d,hd,hm⟩ := joint_mass_max hp hq (Nat.zero_lt_of_lt h.base)
    k b (jointOther z) c u 405504
  refine ⟨d,hd,?_⟩
  by_contra! ht
  obtain ⟨t,n,_,hn,he⟩ := (h.joint_unlimited hz hs hf hh hg hj
    (Nat.mul_pos hc hd.1) ht).retain hp hq hc hd.1
  exact hn.not_ge (hm _ _ he)

theorem joint_massive_uniform (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      ∃ r, JointMass p q z k (jointMain z k) (jointOther z) c u 405504 r ∧
        a (z-1)<r^64 := by
  obtain ⟨w₁,h₁⟩ := joint_scale_uniform k 1 hk (by decide)
  obtain ⟨w,hw⟩ := slot_root_power (d^64) ((m+u+u)*64)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=2^11 := ⟨_,rfl⟩
  refine ⟨w₁+w+27+(2^a₀)^2,?_⟩
  intro p q z c h hz hp hs hf hh ht hc
  have h₃ : 2^a₀≤Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];omega)
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₃
  have hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1 := by
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by rw [←ha₀];exact h₂))
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  obtain ⟨r,hr,hu⟩ := h.joint_massive (u:=u) (by omega) hs hf hh
    (h₁ _ _ _ (by omega) hp hp).maximal.2 hj ht
  have hv := hw _ z h.before (by omega) hn
  rw [Nat.pow_mul,←Nat.mul_pow,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at hv
  have he : (c*z^u*z^u)^64≤a (z-1) := by
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (z^u) (Nat.mul_le_mul_right (z^u) hc)) _)
    exact le_trans (by omega : (d*z^m*z^u*z^u)^64≤a (Nat.sqrt z)) (term_mono
      (by have := Nat.sqrt_lt_self h.base;omega))
  refine ⟨r,hr,?_⟩
  by_contra! hm
  have hg := Nat.pow_lt_pow_left hu (by decide : 2≠0)
  rw [←Nat.pow_mul,show c*r*z^u*z^u=c*z^u*z^u*r by ring,Nat.mul_pow,Nat.pow_two (a _)] at hg
  exact Nat.not_lt_of_ge (Nat.mul_le_mul he hm) hg

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_massive
#print axioms A211384Rounding.joint_massive_uniform
