import A211384Track22FiniteGreedyOriginOrbitScale

/-!
# Every prime of an exit has excess valuation on a lower edge and either a loss or an upper edge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat→Nat}

def originOrbitSlack (z w : Nat) := (z.log2+3)*(w-1)

def OriginOrbitLift (p z i j t w : Nat) :=
  2*originOrbitSlack z w < (originOrbitQuot p i j).factorization t ∧
    (2*originOrbitSlack z w < (lossDiv p p j).factorization t ∨
      originOrbitSlack z w < (Q p (p*i)).factorization t)

theorem OriginOrbitMap.lift (hf : OriginOrbitMap p z f) (hp : 0<p) (hz : 0<z)
    (hi : i∈originCaps p z) (ht : IsPrime t) (hk : 0<k)
    (hd : t^k∣originOrbitPart f j (originOrbit (Nat.lcmUpto b) p z i)) :
    OriginOrbitLift p z i j t (originOrbitPower z b t k) := by
  have hv := origin_orbit_part_chosen ht (Nat.dvd_trans (dvd_pow_self t hk.ne') hd)
  subst j
  have hj := ((origin_caps_iff hz).mp (hf t).1).1.1.1
  have hi' := ((origin_caps_iff hz).mp hi).1.1.1
  have hm := origin_orbit_meet_pos hp hj i
  have he := loss_pos (q:=p) hp hj
  have hq := origin_orbit_quot_pos hp hj i
  have hy := joint_value_dvd hm (q_pos hp (Nat.mul_pos hp hi')) (Nat.gcd_dvd_right ..) t
  have hx := (origin_orbit_power z b t hk).1
  have hn := origin_orbit_pos hp hz (Nat.lcmUpto b) i
  have hw := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hn.ne').mp (Nat.dvd_trans hd
    (origin_orbit_part_sub _ _ f hn))
  rw [originOrbit,joint_value_residual (origin_outside_loss_pos hp hz i)
    (Nat.pow_pos (show 0<originOrbitSpan (Nat.lcmUpto b) z from Nat.pow_pos (Nat.lcmUpto_pos b))),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hw
  obtain ⟨h₁,h₂⟩ := hf.value hp hz hi t
  rw [pow_two,origin_value_mul hq hq] at h₁
  rw [origin_value_mul he (Nat.pow_pos hm),pow_two,origin_value_mul hm hm] at h₂
  unfold OriginOrbitLift originOrbitSlack
  omega

end A211384Rounding
#print axioms A211384Rounding.OriginOrbitMap.lift
