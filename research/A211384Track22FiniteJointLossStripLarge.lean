import A211384Track22FiniteJointLossStripMultiplier
import A211384Track22FiniteTieFreeLcm

/-!
# Bounded prime powers in all the greedy multipliers cannot supply the selected row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointExclusion (z w : Nat) := (Nat.lcmUpto w)^jointLength z

def JointLargeStep (z w r t i : Nat) :=
  0< i ∧ i∣z/r ∧ ¬i∣z/3 ∧ ¬i∣z/5 ∧
    ∃ u, w<t^u ∧ t^u∣multiplier i ∧ t^u∣(a (z/r))

theorem joint_debit_drops (hr : r∈rungBand (5*x) 5) :
    jointLength (15*x/r)<jointLength (15*x) := by
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1
  have hd : r∣15*x := by
    rw [show 15*x=3*(5*x) by omega]
    exact Nat.dvd_mul_left_of_dvd h₂ _
  exact joint_length_drops (joint_debit_eq hr).2 (Nat.div_lt_self (by omega)
    h₁.one_lt) (Nat.div_dvd_of_dvd hd)

theorem JointExclusive.large {l : Finset Nat}
    (h : JointExclusive x (jointExclusion (15*x) w) r t l) (hx : 0<x)
    (hr : r∈rungBand (5*x) 5) :
    ∃ i, JointLargeStep (15*x) w r t i := by
  obtain ⟨ht,k,hk,_,hd,_⟩ := h
  have hu := positive (joint_debit_eq hr).2
  have ha := pair_pos (by decide : 0<3) (by decide : 0<5) hx
  have hb := Nat.lcmUpto_pos w
  have h₁ := ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (joint_debit_pos hr)).ne').mp hd
  rw [jointExclusion,joint_value_residual (joint_debit_pos hr) (Nat.pow_pos hb),
    jointDebit,joint_value_residual hu ha,joint_value_pow] at h₁
  have h₂ := Nat.mul_le_mul_right ((Nat.lcmUpto w).factorization t)
    (joint_debit_drops hr).le
  obtain ⟨i,hi,hdi,hg,hh⟩ := joint_above_level (b:=(L 3 5 x).factorization t)
    (w:=Nat.lcmUpto w) (t:=t) (joint_debit_eq hr).2 (by omega)
  have hf (h : a i∣L 3 5 x) : False := Nat.not_lt_of_ge (joint_value_dvd (positive hi) ha h t) hg
  let u := (multiplier i).factorization t
  have hm := mul_pos_of_step hi
  have ht' := (prime_iff.mp ht).pow_dvd_iff_le_factorization (k:=u) hm.ne'
  have hv : t^u∣multiplier i := ht'.mpr (le_refl _)
  refine ⟨i,hi,hdi,?_,?_,u,?_,hv,Nat.dvd_trans hv (Nat.dvd_trans ?_ (divides hdi))⟩
  · rw [show 15*x/3=5*x by omega]
    exact fun h=>hf (Nat.dvd_trans (divides h) (Nat.dvd_lcm_right ..))
  · rw [show 15*x/5=3*x by omega]
    exact fun h=>hf (Nat.dvd_trans (divides h) (Nat.dvd_lcm_left ..))
  · by_contra! h
    exact Nat.not_lt_of_ge (((prime_iff.mp ht).pow_dvd_iff_le_factorization hb.ne').mp
      (tie_lcm_dvd (Nat.pow_pos (prime_iff.mp ht).pos) h)) hh
  rw [←multiplier_eq hi]
  exact Nat.dvd_mul_right ..

end A211384Rounding
#print axioms A211384Rounding.joint_debit_drops
#print axioms A211384Rounding.JointExclusive.large
