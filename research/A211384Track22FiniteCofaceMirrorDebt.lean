import A211384Track22FiniteCofaceMirrorBill
import A211384Track22FiniteGreedyOriginDebtPeak
import A211384Track22BendDivide

/-!
# Bounding every pair by two common products of earlier multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_debt_factor (hp : IsPrime p) (hr : IsPrime r) (hne : r≠p)
    (hx : 0<x) : G p r x∣originDebtQ p (r*x) :=
  Nat.dvd_trans (Nat.dvd_mul_left ..) (origin_debt_cross hp hr hne.symm hx)

theorem mirror_debt_loss (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hne : r≠p) (hne' : s≠p) (hx : 0<x) :
    Nat.lcm (lossDiv p r x) (lossDiv p s x)∣originDebtQ p (r*s*x) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  apply Nat.lcm_dvd
  · rw [Nat.mul_comm r s,Nat.mul_assoc]
    exact Nat.dvd_trans (loss_common hp' hx) (Nat.dvd_trans (mirror_debt_factor hp hr hne hx)
      (Nat.dvd_trans (Nat.dvd_mul_right ..)
        (origin_debt_cross hp hs hne'.symm (Nat.mul_pos (Nat.zero_lt_of_lt hr.large) hx))))
  · rw [Nat.mul_assoc]
    exact Nat.dvd_trans (loss_common hp' hx) (Nat.dvd_trans (mirror_debt_factor hp hs hne' hx)
      (Nat.dvd_trans (Nat.dvd_mul_right ..)
        (origin_debt_cross hp hr hne.symm (Nat.mul_pos (Nat.zero_lt_of_lt hs.large) hx))))

theorem mirror_debt_bill (hp : IsPrime p) (hr : r∈tailFront p z)
    (hs : s∈tailFront p z) (hne : r≠s) :
    mirrorBill p z r s∣riseNum p p (Nat.gcd (z/r) (z/s))*
      (originDebtQ r (p*(p*(z/r)))*originDebtQ p z) := by
  let x := Nat.gcd (z/r) (z/s)
  have hz : z=r*s*x := (mirror_intersection hp hr hs hne).2.2
  have hx : 0<x := Nat.gcd_pos_of_pos_left _ (joint_index (Finset.mem_filter.mp hr).1).1
  obtain ⟨hr',_,hpr⟩ := Finset.mem_filter.mp hr
  obtain ⟨hs',_,hps⟩ := Finset.mem_filter.mp hs
  have fr := prime_iff.mpr (Nat.mem_primeFactors.mp hr').1
  have fs := prime_iff.mpr (Nat.mem_primeFactors.mp hs').1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hi : z/r=s*x := by
    rw [hz,Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt fr.large)]
  have ha := mirror_debt_loss hp fr fs hpr hps hx
  rw [←hz] at ha
  have he := mirror_debt_factor fr fs hne.symm (Nat.mul_pos hp' (Nat.mul_pos hp' hx))
  rw [Nat.mul_left_comm s p,Nat.mul_left_comm s p x,←hi] at he
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul he ha)

end A211384Rounding
#print axioms A211384Rounding.mirror_debt_factor
#print axioms A211384Rounding.mirror_debt_loss
#print axioms A211384Rounding.mirror_debt_bill
