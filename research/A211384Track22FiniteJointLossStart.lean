import A211384Track22FiniteJointLossWalk

/-!
# Every prime power in the requirement has a nested family of supporting indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointFoot (p q z : Nat) := K p (q*z)*a z

theorem joint_base_pos (hp : 1<p) (hq : 0<q) (hz : 0<z) : 0<jointFoot p q z :=
  Nat.mul_pos (pitch_pos hp (Nat.mul_pos hq hz)) (positive hz)

theorem joint_base_mul (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    jointFoot p q z*a (q*z)=cornerBase p q z := by
  rw [jointFoot,cornerBase,Nat.mul_right_comm,pitch hp (Nat.mul_pos hq hz),
      ←Nat.mul_assoc p q,Nat.mul_comm]

theorem joint_base_top (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) :
    residual (a (p*z)) (jointFoot p q z)=requirement p q z := by
  rw [←quot p z,jointFoot,residual_scale (q_pos (Nat.zero_lt_of_lt hp.large) hz) (positive hz),
    ←tie_share_pitch hp.large hq.large hz,tie_share_formula hp.large hq.large hz,
    Nat.mul_comm (modulus ..)]
  rfl

theorem joint_walk_start (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z))
    (ht : IsPrime t) (hn : 0<n) (he : t^n∣requirement p q z) :
    ∃ f, JointWalk p z (jointFoot p q z) t n f := by
  let d := jointFoot p q z
  have hr := requirement_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz
  have hv := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hr.ne').mp he
  obtain ⟨b,hb,hb',hw⟩ := joint_value_cut hr ht (n-1)
  have h₀ : ∃ i, CornerIndex z i ∧ t^n∣residual (a (p*i)) d := by
    by_contra! hu
    have hd : requirement p q z∣b := by
      rw [←joint_base_top hp hq hz,residual_spec (positive (Nat.mul_pos
        (Nat.zero_lt_of_lt hp.large) hz)),ha]
      refine tie_fund_mod hp hz (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _) ?_
      intro i hi hl hd
      have hj : CornerIndex z i := ⟨hi,hl,hd⟩
      have h₁ := positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi)
      have h₂ := Nat.pos_of_dvd_of_pos (residual_dvd _ d) h₁
      apply (residual_spec h₁).mp
      apply hw _ h₂
      · rw [←joint_base_top hp hq hz]
        exact corner_strip_pair (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hz))
          h₁ (divides (Nat.mul_dvd_mul_left _ hd))
      have := hu i hj
      rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization h₂.ne'] at this
      omega
    have := joint_value_dvd hr hb hd t
    omega
  obtain ⟨i,hi,h₁⟩ := h₀
  obtain ⟨f,hf,_⟩ := joint_walk_build hi h₁
  exact ⟨f,hf⟩

end A211384Rounding
#print axioms A211384Rounding.joint_base_mul
#print axioms A211384Rounding.joint_base_top
#print axioms A211384Rounding.joint_walk_start
