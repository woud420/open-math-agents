import A211384Track22FiniteJointLossSlopeCost

/-!
# Weighted repeated-prime losses at earlier rows cover the cost of deleting whole blocks
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointPush (p z r : Nat) :=
  jointSlide r (p*(z/jointBlock z r)) (if r=2 then 0 else z.factorization r-1)

def jointPushLcm (p z : Nat) := z.primeFactors.lcm (jointPush p z)

theorem joint_push_pos (hp : 0<p) (hr : r∈z.primeFactors) : 0<jointPush p z r :=
  joint_slide_pos (Nat.mem_primeFactors.mp hr).1.pos (Nat.mul_pos hp (joint_block_corner hr).1)

theorem joint_push_lcm_pos (hp : 0<p) : 0<jointPushLcm p z := by
  have hv : 0<∏ r∈z.primeFactors,jointPush p z r :=
    Finset.prod_pos fun _ hr=>joint_push_pos hp hr
  exact Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun _ hr=>Finset.dvd_prod_of_mem _ hr) hv

theorem joint_block_eq (hr : r∈z.primeFactors) :
    jointBlock z r=r^((if r=2 then 0 else z.factorization r-1)+1) := by
  obtain ⟨hr',hd,hz⟩ := Nat.mem_primeFactors.mp hr
  have hl := hr'.factorization_pos_of_dvd hz hd
  rw [jointBlock]
  split
  · rename_i he
    simp [he]
  rw [Nat.sub_add_cancel hl]

theorem joint_push_upper (hp : 0<p) (hr : r∈z.primeFactors) (ht : IsPrime t)
    (hi : CornerIndex z i) (hd : r∣z/i)
    (ha : (a (p*z)).factorization t≤(a (p*i)).factorization t) :
    (a (p*z)).factorization t≤(jointPushLcm p z).factorization t +
      (a (p*(z/jointBlock z r))).factorization t := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hr' := (Nat.mem_primeFactors.mp hr).1
  let n := if r=2 then 0 else z.factorization r-1
  let x := p*(z/jointBlock z r)
  have hx := Nat.mul_pos hp (joint_block_corner hr).1
  have hv : p*z=r^(n+1)*x := by
    unfold x
    rw [show r^(n+1)=jointBlock z r from (joint_block_eq hr).symm,
      Nat.mul_left_comm,Nat.mul_div_cancel' (joint_block_spec hr).2.2]
  have hd' : p*i∣r^n*x := by
    apply Nat.dvd_of_mul_dvd_mul_left hr'.pos
    rw [←Nat.mul_assoc r (r^n),←Nat.pow_succ',←hv,Nat.mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.mul_dvd_mul_right hd i)
      (by rw [Nat.div_mul_cancel hi.2.2]))
  have hw := joint_silent_step ht (prime_iff.mpr hr') (Nat.mul_pos (Nat.pow_pos hr'.pos) hx)
    hd' (Nat.mul_pos hp hi.1) (by rw [←Nat.mul_assoc r (r^n),←Nat.pow_succ',←hv];exact ha)
  have he := joint_slide_value hr'.pos hx hv hw
  exact le_trans he (Nat.add_le_add_right (joint_value_dvd (joint_push_pos hp hr)
    (joint_push_lcm_pos hp) (Finset.dvd_lcm hr) t) _)

end A211384Rounding
#print axioms A211384Rounding.joint_push_pos
#print axioms A211384Rounding.joint_push_lcm_pos
#print axioms A211384Rounding.joint_block_eq
#print axioms A211384Rounding.joint_push_upper
