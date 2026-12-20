import A211384Track22FiniteJointLossWeak

/-!
# A surviving pair for all choices of a polynomially bounded common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointStrong (p q z k b d : Nat) :=
  ∃ r∈jointFront p z, ∃ s∈jointFront q z,
    (z<jointRow p q z b r^k ∧ r^d<jointRow p q z b r) ∧
    (z<jointRow q p z b s^k ∧ s^d<jointRow q p z b s) ∧
    r*s<jointNet p q z b r s^k

theorem Peak.joint_strong (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hk : k=202752) (hb : 0<b) (ht : 16*(b*z^d*z^d)^4≤a (z-1)) :
    JointStrong p q z k b d := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  let c := b*jointWeak p q z b d*jointWeak q p z b d
  have hc : 0<c := Nat.mul_pos (Nat.mul_pos hb (joint_weak_pos hp hq)) (joint_weak_pos hq hp)
  have hm : c≤b*z^d*z^d := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (joint_weak_limit (by omega))) (joint_weak_limit (by omega))
  obtain ⟨r,hr,s,hu,hh,hi,hg⟩ := h.joint_pair hz hs hf hh hj hk hc
    (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)) ht)
  have h₁ : b*jointWeak p q z b d∣c := Nat.dvd_mul_right ..
  have h₂ : b*jointWeak q p z b d∣c := by unfold c;rw [Nat.mul_right_comm];exact Nat.dvd_mul_right ..
  exact ⟨r,hr,s,hu,joint_transfer hp hq hr h.base h₁ hh,joint_transfer hq hp hu h.base h₂ hi,
    lt_of_lt_of_le hg (Nat.pow_le_pow_left (Nat.le_of_dvd (joint_net_pos hp hq hr hu)
      (joint_net_mono hp hq hr hu (Nat.dvd_trans (Nat.dvd_mul_right ..) h₁))) _)⟩

theorem joint_eventual (c m d : Nat) :
    ∃ w, ∀ p q z b, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<b → b≤c*z^m → JointStrong p q z 202752 b d := by
  obtain ⟨w,hw⟩ := slot_root_power (c^4) ((m+d+d)*4)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=2^11 := ⟨_,rfl⟩
  refine ⟨w+27+(2^a₀)^2,?_⟩
  intro p q z b h hz hs hf hh hb ht
  have h₁ : 2^a₀≤Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];omega)
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₁
  have hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1 := by
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by rw [←ha₀];exact h₂))
  apply h.joint_strong (by omega) hs hf hh hj rfl hb
  have hv := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  rw [Nat.pow_mul,←Nat.mul_pow,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at hv
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right (z^d) (Nat.mul_le_mul_right (z^d) ht)) _))
  exact le_trans hv (term_mono (by have := Nat.sqrt_lt_self h.base;omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_strong
#print axioms A211384Rounding.joint_eventual
