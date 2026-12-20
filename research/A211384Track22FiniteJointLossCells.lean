import A211384Track22FiniteJointLossFar

/-!
# Only prime deletions on both small sides can support a large common denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointFront (p z : Nat) := rungFront p z (jointLevel p z)

def jointCell (p q z r s : Nat) := cornerRaw p q z (z/r) (z/s)

def jointCells (p q z : Nat) := jointFront p z ×ˢ jointFront q z

def jointCore (p q z : Nat) :=
  (jointCells p q z).lcm (fun v=>jointCell p q z v.1 v.2)

theorem joint_index (hr : r∈z.primeFactors) : CornerIndex z (z/r) :=
  ⟨(tie_mass_div hr).1,(tie_mass_div hr).2,Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr).2.1⟩

theorem joint_cell_dvd (hp : 0<p) (hq : 0<q)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) :
    jointCell p q z r s ∣ residual (spanRisePart p z r) (Q p (q*(z/s))) :=
  corner_net_direct hp hq (tie_mass_div hr).1 (joint_index hs)

theorem joint_cell_swap (p q z r s : Nat) : jointCell p q z r s=jointCell q p z s r :=
  corner_link_swap p q z (z/r) (z/s)

theorem joint_cell_pos (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) :
    0<jointCell p q z r s :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.mul_pos (positive (Nat.mul_pos hp (tie_mass_div hr).1))
      (positive (Nat.mul_pos hq (tie_mass_div hs).1)))

theorem joint_escape (hp : 0<p) (hr : r∈z.primeFactors) (hf : r∉jointFront p z) :
    spanRisePart p z r∣jointFar p z := by
  have hv := (tie_mass_div hr).1
  have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1
  apply (residual_spec (positive (Nat.mul_pos hp hv))).mpr
  by_cases hh : r=p
  · subst r
    rw [he];exact Nat.dvd_mul_left ..
  have ht : p^jointLevel p z<r :=
    Nat.lt_of_not_ge fun hu=>hf (Finset.mem_filter.mpr ⟨hr,hu,hh⟩)
  rw [←quot]
  exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun s=>Q p (z/s))
    (show r∈rungRest p z (jointLevel p z) from Finset.mem_filter.mpr ⟨hr,ht⟩))
    (divides (joint_index hr).2.2)

theorem joint_cell_limit (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors)
    (hs : s∈z.primeFactors) :
    jointCell p q z r s∣jointFar p z*jointFar q z*jointCore p q z := by
  by_cases hf : r∈jointFront p z
  · by_cases hf' : s∈jointFront q z
    · apply Nat.dvd_mul_left_of_dvd
      let f := fun v : Nat×Nat=>jointCell p q z v.1 v.2
      change f (r,s)∣(jointCells p q z).lcm f
      exact Finset.dvd_lcm (show (r,s)∈jointCells p q z from Finset.mem_product.mpr ⟨hf,hf'⟩)
    rw [joint_cell_swap]
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.dvd_trans (joint_cell_dvd hq hp hs hr) (Nat.dvd_trans
      (residual_dvd ..) (joint_escape hq hs hf'))
  apply Nat.dvd_mul_right_of_dvd
  apply Nat.dvd_mul_right_of_dvd
  exact Nat.dvd_trans (joint_cell_dvd hp hq hr hs) (Nat.dvd_trans
    (residual_dvd ..) (joint_escape hp hr hf))

theorem PrimeCut.joint (hi : PrimeCut z i) :
    z/i∈z.primeFactors ∧ z/(z/i)=i := by
  have hz := lt_trans hi.1.1 hi.1.2.1
  have hv := Nat.mul_div_cancel' hi.1.2.2
  have ht := hi.2.large
  refine ⟨Nat.mem_primeFactors.mpr ⟨prime_iff.mp hi.2,Nat.div_dvd_of_dvd hi.1.2.2,hz.ne'⟩,?_⟩
  exact Nat.mul_left_cancel (by omega : 0<z/i) (by rw [Nat.mul_div_cancel'
    (Nat.div_dvd_of_dvd hi.1.2.2),Nat.mul_comm,hv])

theorem joint_core_limit (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z∣jointFar p z*jointFar q z*jointCore p q z := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨u,v,hu,hv,hd⟩ := prime_cut_raw hp' hq' hi hj
  apply Nat.dvd_trans hd
  have ht := joint_cell_limit hp' hq' hu.joint.1 hv.joint.1
  rwa [jointCell,hu.joint.2,hv.joint.2] at ht

end A211384Rounding
#print axioms A211384Rounding.joint_cell_dvd
#print axioms A211384Rounding.joint_escape
#print axioms A211384Rounding.joint_core_limit
