import A211384Track22FiniteJointLossFusion

/-!
# At a saturated divisor all earlier composite sources must lie underneath
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_dominate (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hu : 1<u) (hv : 1<v)
    (hc : ¬IsPrime u) (hd : ¬IsPrime v) (h₁ : t∣multiplier u) (h₂ : t∣multiplier v)
    (hn : i<p*q*z) (ha : i∣p*q*z) (hi : u∣i) (hj : v∣i)
    (hs : (a i).factorization t≤(a u).factorization t) : v∣u := by
  have hu' := Nat.zero_lt_of_lt hu
  have hv' := Nat.zero_lt_of_lt hv
  have hl := Nat.lcm_pos hu' hv'
  have hx := Nat.dvd_lcm_left u v
  have hy := Nat.dvd_lcm_right u v
  have hw := Nat.lcm_dvd hi hj
  have hi' := Nat.pos_of_dvd_of_pos ha (Nat.mul_pos
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.right.large)) (Nat.zero_lt_of_lt h.base))
  have hf := h.joint_lcm_mult ht he hu hv hc hd h₁ h₂
    (lt_of_le_of_lt (Nat.le_of_dvd hi' hw) hn) (Nat.dvd_trans hw ha)
  by_contra h₀
  have hne : u≠Nat.lcm u v := fun e=>h₀ (e.symm ▸ hy)
  have hj' := ((multiplier_dvd_iff hl).mp hf).2 u hu'
    (lt_of_le_of_ne (Nat.le_of_dvd hl hx) hne) hx
  have ht' := Nat.zero_lt_of_lt ht.large
  have hm := joint_value_dvd (Nat.mul_pos ht' (positive hu')) (positive hi')
    (Nat.dvd_trans hj' (divides hw)) t
  rw [joint_value_mul ht' (positive hu')] at hm
  have ha' := ((prime_iff.mp ht).dvd_iff_one_le_factorization ht'.ne').mp (dvd_refl _)
  omega

theorem JointFirst.sat (h : JointFirst p z (jointFoot p q z) t n i)
    (hp : IsPrime p) (hq : IsPrime q) (ht : IsPrime t)
    (hn : n=(requirement p q z).factorization t) (hn' : 0<n) :
    (a (p*z)).factorization t=(a (p*i)).factorization t := by
  have hz := Nat.zero_lt_of_lt h.1.2.1
  have hv : jointVal p q z t z=n := by
    rw [jointVal,joint_base_top hp hq hz,hn]
  have hi := h.val hp ht
  have hq' := Nat.zero_lt_of_lt hq.large
  have he := joint_val_le (t:=t) hp hq hz h.1
  rw [joint_val_rw hp.large hq' hz hz (by omega),
    joint_val_rw hp.large hq' hz h.1.1 (by omega)]
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_dominate
#print axioms A211384Rounding.JointFirst.sat
