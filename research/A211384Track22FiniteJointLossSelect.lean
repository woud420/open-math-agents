import A211384Track22FiniteJointLossWitness

/-!
# Distinct lower bounds for two powers of the same prime on the opposite sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointExp (t b : Nat) := (Nat.lcmUpto b).factorization t

theorem joint_exp_lt (ht : IsPrime t) (b : Nat) : b<t^(jointExp t b+1) := by
  by_contra! he
  have hv := (prime_iff.mp ht).pow_dvd_iff_le_factorization (k:=jointExp t b+1) (Nat.lcmUpto_pos b).ne'
  have hg := hv.mp (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) he)
  unfold jointExp at hg
  omega

theorem joint_select (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hd : 0<d)
    (he : d*(Nat.lcmUpto b)^(k+1)*(Nat.lcmUpto w)^z.log2<requirement p q z) :
    ∃ i j t, IsPrime t ∧ JointSlope p q z k (jointExp t b) (jointExp t w) d t i j ∧
      ∀ u v, u+v< i+j → ¬JointSlope p q z k (jointExp t b) (jointExp t w) d t u v := by
  have hx := requirement_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz
  have hu := Nat.pow_pos (Nat.lcmUpto_pos b) (n:=k+1)
  have hv := Nat.pow_pos (Nat.lcmUpto_pos w) (n:=z.log2)
  have hy := Nat.mul_pos (Nat.mul_pos hd hu) hv
  obtain ⟨t,m,ht,_,hm,hn⟩ := corner_factor hx hy
    (fun hh=>Nat.not_le_of_gt he (Nat.le_of_dvd hy hh))
  have ht' := prime_iff.mp ht
  have hh := Nat.lt_of_not_ge fun hg=>hn ((ht'.pow_dvd_iff_le_factorization hy.ne').mpr hg)
  have hh' := lt_of_lt_of_le hh ((ht'.pow_dvd_iff_le_factorization hx.ne').mp hm)
  rw [joint_value_mul (Nat.mul_pos hd hu) hv,joint_value_mul hd hu,
    joint_value_pow,joint_value_pow] at hh'
  obtain ⟨i,j,hi,hj⟩ := joint_value_min hp hq hz ht ha hb hh'
  exact ⟨i,j,t,ht,hi,hj⟩

theorem joint_gross (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hd : c∣d)
    (hw : t∣residual (cornerRaw p q z i j) d) :
    t∣residual (cornerRaw p q z i j) c ∧ t∣residual (requirement p q z) c ∧
      (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ t∣residual (lossDiv p q (Nat.lcm i j)) c)) := by
  have hh := corner_raw_need hp hq hz hi hj
  have hr := requirement_pos hp hq hz
  have hx := Nat.pos_of_dvd_of_pos hh hr
  have hg := Nat.dvd_trans hw (corner_restrict hx hx (Nat.dvd_refl _) hd)
  refine ⟨hg,Nat.dvd_trans hw (corner_restrict hx hr hh hd),?_⟩
  have hm := Nat.lcm_dvd hi.2.2 hj.2.2
  rcases (Nat.le_of_dvd hz hm).eq_or_lt with h|h
  · exact .inl h
  have hv := Nat.lcm_pos hi.1 hj.1
  have ha := corner_earlier hp hq hi.1 hj.1 hv h hm (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
  have hh' : 0<lossDiv p q (Nat.lcm i j) :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp hv)
  exact .inr ⟨h,Nat.dvd_trans hw (corner_restrict hx hh' ha hd)⟩

end A211384Rounding
#print axioms A211384Rounding.joint_exp_lt
#print axioms A211384Rounding.joint_select
#print axioms A211384Rounding.joint_gross
