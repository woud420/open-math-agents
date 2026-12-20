import A211384Track22FiniteJointLossAllSix

/-!
# After the diagonal losses, each prime gives a directed relation with strictly increasing weight
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointArrow (p q z d i j : Nat) :=
  residual (cornerRaw p q z i j) d

theorem joint_arrow_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    0<jointArrow p q z d i j :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))))

theorem joint_arrow_val (hp : 0<p) (hq : 0<q) (hz : 0<z) (hd : 0<d) (hi : 0< i)
    (hj : 0<j) (t : Nat) :
    (jointArrow p q z d i j).factorization t=(a (p*i)).factorization t+
      (a (q*j)).factorization t-((cornerBase p q z).factorization t+d.factorization t) := by
  have hu := positive (Nat.mul_pos hp hi)
  have hv := positive (Nat.mul_pos hq hj)
  have hc : 0<cornerBase p q z := Nat.mul_pos (positive hz) (modulus_pos _)
  change (residual (residual _ (cornerBase ..)) _).factorization t=_
  rw [←residual_cancel (Nat.mul_pos hu hv),joint_value_residual (Nat.mul_pos hu hv)
    (Nat.mul_pos hc hd),joint_value_mul hu hv,joint_value_mul hc hd]

theorem joint_arrow_loop (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i)
    (hd : riseZ p q z∣d) : jointArrow p q z d i i=1 := by
  obtain ⟨r,hr⟩ := joint_complement_exists hi
  obtain ⟨hr',hu,_⟩ := Nat.mem_primeFactors.mp hr
  have hh : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨hr',
    Nat.dvd_trans hu hi.complement.2.1,(Nat.zero_lt_of_lt hi.2.1).ne'⟩
  exact rise_unit (Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.mul_pos (positive (Nat.mul_pos hp hi.1)) (positive (Nat.mul_pos hq hi.1))))
      (Nat.dvd_trans (joint_common_delete hp hq hi hi hh hu hu) hd)

theorem joint_arrow_add (hp : 0<p) (hq : 0<q) (hd : 0<d) (hv : riseZ p q z∣d)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hk : CornerIndex z k)
    (ht : IsPrime t) (hu : 0<u) (hw : 0<w)
    (h₁ : t^u∣jointArrow p q z d i j) (h₂ : t^w∣jointArrow p q z d j k) :
    t^(u+w)∣jointArrow p q z d i k := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have ha := congrArg (fun x : Nat=>x.factorization t) (joint_arrow_loop hp hq hj hv)
  rw [Nat.factorization_one,Finsupp.zero_apply] at ha
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (joint_arrow_pos hp hq hi.1 hj.1).ne'] at h₁
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (joint_arrow_pos hp hq hj.1 hk.1).ne'] at h₂
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (joint_arrow_pos hp hq hi.1 hk.1).ne']
  rw [joint_arrow_val hp hq hz hd hi.1 hj.1] at h₁
  rw [joint_arrow_val hp hq hz hd hj.1 hk.1] at h₂
  rw [joint_arrow_val hp hq hz hd hj.1 hj.1] at ha
  rw [joint_arrow_val hp hq hz hd hi.1 hk.1]
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_arrow_pos
#print axioms A211384Rounding.joint_arrow_val
#print axioms A211384Rounding.joint_arrow_loop
#print axioms A211384Rounding.joint_arrow_add
