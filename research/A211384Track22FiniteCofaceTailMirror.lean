import A211384Track22FiniteCofaceTailDescent
import A211384Track22FiniteGreedyOriginRise
import A211384Track22OriginCornerRise

/-!
# Recovering all primary components together at an earlier repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat}

theorem TailHit.diagonal (h : TailHit p p z b d t i r)
    (hp : IsPrime p) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (ht : t∈(tailDebt p p z b d).primeFactors) (hu : CornerIndex z u) (hi : i∣u) :
    (tailDebt p p z b d).factorization t ≤
      (residual (lossDiv p p u) (d*b^3)).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have ha := h.grid h hp hp hz hb hd ht
  have ha' := corner_earlier hp' hp' h.1.1 h.1.1 hu.1 hu.2.1 hu.2.2 hi hi
  have hx := loss_pos (q:=p) hp' hu.1
  have hh := joint_value_dvd (Nat.pos_of_dvd_of_pos ha' hx) hx ha' t
  rw [joint_value_residual hx (Nat.mul_pos hd (Nat.pow_pos hb)),
      joint_value_mul hd (Nat.pow_pos hb), joint_value_pow]
  omega

theorem TailRows.diagonal {W : Nat → Nat} (h : TailRows p p z b d W l e)
    (hp : IsPrime p) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (hr : r∈l) (hu : CornerIndex z u) (hi : z/r∣u) :
    tailBlock p p z b d l e r∣residual (lossDiv p p u) (d*b^3) := by
  obtain ⟨hw,hm,_,ha⟩ := h r hr
  have hv := Nat.zero_lt_of_lt hw
  have hx := loss_pos (q:=p) (Nat.zero_lt_of_lt hp.large) hu.1
  have hy := Nat.pos_of_dvd_of_pos (residual_dvd _ (d*b^3)) hx
  apply (Nat.factorization_le_iff_dvd hv.ne' hy.ne').mp
  intro t
  by_cases ht : t∈(tailBlock p p z b d l e r).primeFactors
  · obtain ⟨hp',ht',_⟩ := Nat.mem_primeFactors.mp ht
    obtain ⟨hm',_,_,i,_,hh,_⟩ := ha t (prime_iff.mpr hp') ht'
    have hn := Nat.dvd_trans hm (Nat.gcd_dvd_left ..)
    exact Nat.le_trans (joint_value_dvd hv (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hm').2.2) hn t)
      (hh.diagonal hp hz hb hd hm' hu (Nat.dvd_trans hh.2.1 hi))
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at ht
    rw [ht]
    exact Nat.zero_le _

end A211384Rounding
#print axioms A211384Rounding.TailHit.diagonal
#print axioms A211384Rounding.TailRows.diagonal
