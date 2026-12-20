import A211384Track22FiniteJointLossConcentrate

/-!
# A fourth-root bound for large prime-power deletions with unrestricted p
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointWall (p z : Nat) := (2*p+1)^jointLevel (2*p+1) z

def jointLargeBlocks (p z : Nat) := z.primeFactors.filter (fun r=>jointWall p z<jointBlock z r)

def jointOutside (p z : Nat) :=
  ∏ r∈jointLargeBlocks p z, Q p (z/jointBlock z r)

theorem joint_outside_pos (hp : 0<p) : 0<jointOutside p z :=
  Finset.prod_pos fun _ hr=>q_pos hp (joint_block_corner (Finset.mem_filter.mp hr).1).1

theorem joint_large_count (hp : 0<p) (hz : 0<z) :
    (jointLargeBlocks p z).card≤rootIndex (2*p+1) z := by
  let l := jointLargeBlocks p z
  have he : (jointWall p z+1)^l.card≤z := by
    rw [←Finset.prod_const]
    apply Nat.le_trans (Finset.prod_le_prod' (s:=l) (g:=fun r=>jointBlock z r)
      (fun i hi=>(Finset.mem_filter.mp hi).2))
    apply Nat.le_of_dvd hz
    apply Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hz.ne']
    apply Finset.prod_dvd_prod_of_dvd
    exact fun r hr=>joint_block_power hr
  exact Nat.le_of_not_lt fun hh=>Nat.not_le_of_gt (joint_level_size (by omega : 1<2*p+1))
    (le_trans (Nat.pow_le_pow_right (by omega) hh) he)

theorem JointMixed.delete (h : JointMixed z) (hr : r∈z.primeFactors) :
    1<z/jointBlock z r := by
  obtain ⟨s,hs,hd,hn⟩ := h r
  have hi := joint_block_corner hr
  have hv := hi.1
  by_contra! hh
  have he := Nat.mul_div_cancel' (joint_block_spec hr).2.2
  rw [show z/jointBlock z r=1 by omega,Nat.mul_one] at he
  have hx := (prime_iff.mp hs).dvd_of_dvd_pow
    (Nat.dvd_trans hd (by rw [←he];exact joint_block_power hr))
  exact hn (((prime_iff.mpr (Nat.mem_primeFactors.mp hr).1).factors s hx).resolve_left
    (by have := hs.large;omega))

theorem Prior.joint_outside (h : Prior n) (hp : IsPrime p)
    (hz : 1<z) (hn : z≤n) (hs : JointMixed z) :
    jointOutside p z^4≤a (z-1) := by
  have hc := joint_large_count (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hz)
  have hx : jointOutside p z^(4*rootIndex (2*p+1) z)≤a (z-1)^rootIndex (2*p+1) z := by
    apply le_trans _ (Nat.pow_le_pow_right (positive (by omega)) hc)
    rw [jointOutside,←Finset.prod_pow,←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hr,hb⟩ := Finset.mem_filter.mp hr
    apply h.span_repeat_strict hp (hs.delete hr) _ hn
    apply le_trans _ (Nat.le_of_eq (Nat.mul_div_cancel' (joint_block_spec hr).2.2))
    apply Nat.mul_le_mul_right
    apply le_trans _ hb.le
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  rw [Nat.pow_mul] at hx
  exact Nat.le_of_not_lt fun hh=>Nat.not_le_of_gt (Nat.pow_lt_pow_left hh
    (by unfold rootIndex;omega : rootIndex (2*p+1) z≠0)) hx

end A211384Rounding
#print axioms A211384Rounding.joint_outside_pos
#print axioms A211384Rounding.joint_large_count
#print axioms A211384Rounding.JointMixed.delete
#print axioms A211384Rounding.Prior.joint_outside
