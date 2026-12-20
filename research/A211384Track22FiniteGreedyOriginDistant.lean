import A211384Track22FiniteGreedyOriginCover

/-!
# The first term can be transported to a nonunit divisor before invoking growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_term_dvd (hp : 0<p) (hi : 0< i) (hj : 0<j) (hh : i∣j) (z d : Nat) :
    originTerm p z d i∣originTerm p z d j := by
  have h₁ := positive (Nat.mul_pos hp hi)
  have h₂ := positive (Nat.mul_pos hp hj)
  rw [originTerm,originTerm,tieAt,tieAt,←residual_cancel h₁,←residual_cancel h₂]
  exact corner_restrict h₁ h₂ (divides (Nat.mul_dvd_mul_left _ hh)) (Nat.dvd_refl _)

theorem origin_transport (hz : 1<z) (hn : ¬Nat.Prime z) (hi : CornerIndex z i)
    (hk : k^2*i≤z) : ∃ j,CornerIndex z j ∧ i∣j ∧ 1<j ∧ k*j≤z := by
  have hv := hi.1
  by_cases he : 1< i
  · exact ⟨i,hi,Nat.dvd_refl _,he,le_trans (Nat.mul_le_mul_right i
      (Nat.le_self_pow (by decide : 2≠0) k)) hk⟩
  have h₁ : i=1 := by omega
  rw [h₁,Nat.mul_one] at hk
  have h₂ := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hz) hn
  have h₃ := (Nat.minFac_prime (by omega : z≠1)).two_le
  have h₄ := Nat.mul_le_mul_right z.minFac h₃
  have h₅ := h₂
  rw [Nat.pow_two] at h₅
  refine ⟨z.minFac,⟨by omega,by omega,Nat.minFac_dvd _⟩,by rw [h₁];exact one_dvd _,by omega,?_⟩
  by_contra! h₆
  have he := Nat.pow_lt_pow_left h₆ (by decide : 2≠0)
  rw [Nat.mul_pow] at he
  exact Nat.not_lt_of_ge (by rw [Nat.pow_two];exact Nat.mul_le_mul hk h₂) he

theorem Prior.origin_distant (h : Prior n) (hp : IsPrime p) (hz : 1<z)
    (hn : z≤n) (hc : ¬Nat.Prime z) (hi : CornerIndex z i) (hk : ((2*p+1)^k)^2*i≤z)
    (d : Nat) : originTerm p z d i^k≤a (z-1) := by
  obtain ⟨j,hj,hd,h₁,h₂⟩ := origin_transport hz hc hi hk
  have hp' := Nat.zero_lt_of_lt hp.large
  have he := Nat.dvd_trans (origin_term_dvd hp' hi.1 hj.1 hd z d) (origin_term_quot hp' hj)
  exact le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd (q_pos hp' hj.1) he) _)
    (h.span_repeat_strict hp h₁ h₂ hn)

end A211384Rounding
#print axioms A211384Rounding.origin_term_dvd
#print axioms A211384Rounding.origin_transport
#print axioms A211384Rounding.Prior.origin_distant
