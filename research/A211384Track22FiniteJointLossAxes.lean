import A211384Track22FiniteJointLossPrior

/-!
# An unconditional scale in both prime parameters and a polynomial scale for short chains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_exact_scale (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<16*requirement p q z) :
    a (z-1)<jointStepShare p q z^(jointStages p q z+4) := by
  obtain ⟨hd,_,_,hb⟩ := h.joint_steps hz hs hf
  apply lt_of_lt_of_le hh
  rw [Nat.pow_add,Nat.mul_comm (jointStepShare _ _ _ ^ _) ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hb 4)
    (Nat.le_of_dvd (Nat.pow_pos (by omega)) hd)

theorem Peak.joint_scale_all (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<16*requirement p q z)
    (hm : 72≤jointBits z) :
    z<jointStepShare p q z^(1408*jointBits z) ∧
    z^jointLog z<jointStepShare p q z^(704*(jointStages p q z+4)*jointBits z) ∧
    (∀ k, 0<k → jointStages p q z≤k*spanWidth z →
      z<jointStepShare p q z^(13376*k)) := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  have hv := h.joint_exact_scale hz hs hf hh
  obtain ⟨hl,hl',hu,_⟩ := joint_bits_lower h.base (by omega)
  have ha := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le h.base.ne_zero) hu)
  have hb := le_trans (joint_stages_le (p:=p) (q:=q) h.base)
    (Nat.succ_le_succ (joint_length_log (Nat.zero_lt_of_lt h.base)))
  have hs₀ : jointBits z≤jointLog z := by
    have hg := joint_bits_square (by omega : 40≤jointBits z)
    have := le_trans ((Nat.le_self_pow (by decide : (2:Nat)≠0) (jointBits z+1)))
      (le_trans hg (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hl'))
    omega
  refine ⟨?_,h.before.joint_power_scale h.base hn hm hv (by positivity) (by exact Nat.le_of_eq (by ring)),?_⟩
  · conv => lhs;rw [←Nat.pow_one z]
    apply h.before.joint_power_scale h.base hn hm hv (by omega)
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (by omega : jointStages p q z+4≤2*jointLog z)))
    exact Nat.le_of_eq (by ring)
  intro k hk hk'
  conv => lhs;rw [←Nat.pow_one z]
  apply h.before.joint_power_scale h.base hn hm hv (by omega)
  have ht : (jointStages p q z+4)*jointBits z≤19*k*jointLog z := by
    rw [Nat.add_mul]
    have ht : jointStages p q z*jointBits z≤k*(15*jointLog z) := le_trans (Nat.mul_le_mul_right (jointBits z) hk')
      (by rw [Nat.mul_assoc,Nat.mul_comm (spanWidth z)]
          exact Nat.mul_le_mul_left _ (joint_width h.base (by omega)))
    rw [Nat.mul_assoc 19]
    rw [Nat.mul_left_comm k] at ht
    have := Nat.le_mul_of_pos_left (jointLog z) hk
    omega
  rw [Nat.mul_assoc (704*1)]
  exact le_trans (Nat.mul_le_mul_left _ ht) (Nat.le_of_eq (by ring))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_exact_scale
#print axioms A211384Rounding.Peak.joint_scale_all
