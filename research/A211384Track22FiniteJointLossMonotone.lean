import A211384Track22FiniteJointLossMatrix
import A211384Track22LevelDivisor

/-!
# Without an earlier denominator, each eligible prime quotient has nondecreasing valuation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_no_rise_step (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hr : IsPrime r) (hx : 1<x)
    (hu : 0<u) (ho : r≠2 ∨ ¬2∣u)
    (hn : r*(u*x)<p*q*z) (hd : r*(u*x)∣p*q*z) :
    (Q r x).factorization t≤(Q r (u*x)).factorization t := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h₀ : u=1
    · rw [h₀,Nat.one_mul]
    obtain ⟨s,hs,v,hsv⟩ := prime_factor (by omega : 1<u)
    subst u
    have hv := Nat.pos_of_mul_pos_left hu
    have hy := lt_index hs.large hv
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hy
      (by omega : 0<x)) (Nat.zero_lt_of_lt hr.large)
    have ho' : r≠2 ∨ ¬2∣v := ho.imp_right fun hn hv' =>
      hn (Nat.dvd_trans hv' (Nat.dvd_mul_left ..))
    have ho'' : r≠2 ∨ s≠2 := ho.imp_right fun hn he =>
      hn (by rw [he];exact Nat.dvd_mul_right ..)
    have hg := ih v hy hv ho' (lt_trans hm hn) (Nat.dvd_trans
      (Nat.mul_dvd_mul_left r (Nat.mul_dvd_mul_right (Nat.dvd_mul_left ..) _)) hd)
    rw [Nat.mul_assoc s v,←Nat.mul_assoc r s] at hn hd
    rw [Nat.mul_assoc s v]
    have hl := Nat.le_mul_of_pos_left x hv
    have hx' := lt_of_lt_of_le hx hl
    have hy' := Nat.zero_lt_of_lt hx'
    have h₁ := q_pos (Nat.zero_lt_of_lt hr.large) hy'
    have h₂ := q_pos (Nat.zero_lt_of_lt hr.large)
      (Nat.mul_pos (Nat.zero_lt_of_lt hs.large) hy')
    apply le_trans hg
    by_contra! hh
    apply he
    apply h.origin_earlier_payment ⟨hr,hs,ho''⟩ hx' hn hd ht.large
    exact ((prime_iff.mp ht).dvd_iff_one_le_factorization
      (loss_pos (Nat.zero_lt_of_lt hr.large) hy').ne').mpr
        (by rw [lossDiv,joint_value_residual h₁ h₂];omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_no_rise_step
