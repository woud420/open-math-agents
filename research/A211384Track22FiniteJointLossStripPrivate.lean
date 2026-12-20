import A211384Track22FiniteJointLossStripLarge

/-!
# Private multipliers at incomparable divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointPrivate (z r t j : Nat) (l : Finset Nat) :=
  0<j ∧ j∣z/r ∧ ¬j∣z/3 ∧ ¬j∣z/5 ∧
  (∀ s∈l, s≠r → ¬j∣z/s) ∧ t∣multiplier j ∧
    (a j).factorization t=(a (z/r)).factorization t

theorem joint_private_minimum (hi : 0< i) (ht : IsPrime t)
    (he : 0<(a i).factorization t) :
    ∃ j, 0<j ∧ j∣i ∧ t∣multiplier j ∧ (a j).factorization t=(a i).factorization t := by
  let P := fun j=>0<j ∧ j∣i ∧ (a j).factorization t=(a i).factorization t
  obtain ⟨j,⟨hj,hd,hv⟩,hl⟩ := least_of_exists (P:=P) ⟨i,hi,Nat.dvd_refl _,rfl⟩
  have hu : (modulus j).factorization t≤(a i).factorization t-1 := by
    apply origin_modulus_bound hj
    intro u hu hh hg
    have h₁ := Nat.dvd_trans hg hd
    have h₂ := joint_value_dvd (positive hu) (positive hi) (divides h₁) t
    have h₃ : (a u).factorization t≠(a i).factorization t :=
      fun h=>hl _ hh ⟨hu,h₁,h⟩
    omega
  refine ⟨j,hj,hd,?_,hv⟩
  have hm := mul_pos_of_step hj
  rw [←multiplier_eq hj,joint_value_mul hm (modulus_pos _)] at hv
  exact ((prime_iff.mp ht).dvd_iff_one_le_factorization hm.ne').mpr (by omega)

theorem joint_net_value (hr : r∈rungBand (5*x) 5) (hd : 0<d) (t : Nat) :
    (jointNetDebit x d r).factorization t=
      (a (15*x/r)).factorization t-(L 3 5 x).factorization t-d.factorization t := by
  have h₀ := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).2.2
  rw [jointNetDebit,joint_value_residual (joint_debit_pos hr) hd,
    jointDebit,joint_value_residual (positive (joint_debit_eq hr).2)
      (pair_pos (by decide) (by decide) (by omega))]

theorem JointExclusive.private_step {l : Finset Nat}
    (h : JointExclusive x d r t l) (hx : 0<x) (hd : 0<d)
    (hl : l⊆rungBand (5*x) 5) (hr : r∈l) :
    ∃ j, JointPrivate (15*x) r t j l := by
  obtain ⟨ht,k,hk,_,hu,hv⟩ := h
  have hp (s : Nat) (hs : s∈l) : 0<jointNetDebit x d s :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (joint_debit_pos (hl hs))
  have h₁ := ((prime_iff.mp ht).pow_dvd_iff_le_factorization (hp _ hr).ne').mp hu
  rw [joint_net_value (hl hr) hd] at h₁
  obtain ⟨j,hj,hg,hf,he⟩ := joint_private_minimum (joint_debit_eq (hl hr)).2 ht (by omega)
  have ha := pair_pos (by decide : 0<3) (by decide : 0<5) hx
  have hh (h : a j∣L 3 5 x) : False := by
    have := joint_value_dvd (positive hj) ha h t
    omega
  refine ⟨j,hj,hg,?_,?_,?_,hf,he⟩
  · rw [show 15*x/3=5*x by omega]
    exact fun h=>hh (Nat.dvd_trans (divides h) (Nat.dvd_lcm_right ..))
  · rw [show 15*x/5=3*x by omega]
    exact fun h=>hh (Nat.dvd_trans (divides h) (Nat.dvd_lcm_left ..))
  intro s hs hn hj'
  apply hv _ hs hn
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (hp _ hs).ne',
    joint_net_value (hl hs) hd]
  have := joint_value_dvd (positive hj) (positive (joint_debit_eq (hl hs)).2) (divides hj') t
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_private_minimum
#print axioms A211384Rounding.joint_net_value
#print axioms A211384Rounding.JointExclusive.private_step
