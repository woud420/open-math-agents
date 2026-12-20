import A211384Track22FiniteJointLossPlacePoly
import A211384Track22FiniteGreedyOriginDampedWitness

/-!
# Allow for bounded prime powers while retaining the common denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointTag (p q z b d r : Nat) :=
  residual (originDamped p z b (z/r)) (K p (q*z)*d)

theorem joint_tag_pos (hp : 0<p) (hr : r∈z.primeFactors) :
    0<jointTag p q z b d r :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_damped_pos hp (tie_mass_div hr).1)

theorem joint_tag_dvd (hp : 0<p) (hr : r∈z.primeFactors) :
    jointTag p q z b d r∣spanRisePart p z r :=
  Nat.dvd_trans (residual_dvd ..) (origin_damped_dvd hp (tie_mass_div hr).1)

theorem joint_damped_pay (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z)) (b : Nat) :
    Q p z∣(z.primeFactors.erase p).lcm (fun r=>originDamped p z b (z/r))*b^z.log2 := by
  obtain ⟨l,hl,_,hd⟩ := joint_pair_support hp hz ha (Nat.dvd_refl _)
  apply Nat.dvd_trans hd
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp (hl hr)).2
  have hi := Nat.div_pos (Nat.le_of_dvd hz h₂) h₁.pos
  have hd : originScaled p z b (z/r)∣originDamped p z b (z/r) :=
    Finset.dvd_lcm (f:=originScaled p z b) (Nat.mem_divisors_self _ hi.ne')
  apply Nat.dvd_trans ((residual_spec (coface_free_pos (Nat.zero_lt_of_lt hp.large) hi)).mp hd)
  exact Nat.mul_dvd_mul (Finset.dvd_lcm (f:=fun r=>originDamped p z b (z/r)) (hl hr))
    (Nat.pow_dvd_pow _ (tie_log_drop hi (Nat.div_lt_self hz h₁.one_lt) (Nat.div_dvd_of_dvd h₂)))

theorem joint_tag_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (b d : Nat) :
    residual (requirement p q z) (d*b^z.log2)∣
      (z.primeFactors.erase p).lcm (jointTag p q z b d) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [←joint_base_top hp hq hz,jointFoot,←quot p z,residual_scale (q_pos hp' hz) (positive hz),
    ←residual_cancel (q_pos hp' hz)]
  apply (residual_spec (q_pos hp' hz)).mpr
  rw [←Nat.mul_assoc (K ..),←Nat.mul_assoc]
  apply Nat.dvd_trans (joint_damped_pay hp hz ha b)
  apply Nat.mul_dvd_mul_right
  apply Finset.lcm_dvd
  intro r hr
  exact (residual_spec (origin_damped_pos hp' (tie_mass_div (Finset.mem_erase.mp hr).2).1)).mp
    (Finset.dvd_lcm (f:=jointTag p q z b d) hr)

end A211384Rounding
#print axioms A211384Rounding.joint_tag_cover
