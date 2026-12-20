import A211384Track22FiniteJointLossStripPrivate

/-!
# Each private multiplier has a large prime power on the same divisor chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointExclusive.large_below {l : Finset Nat}
    (h : JointExclusive x (jointExclusion (15*x) w) r t l) (hx : 0<x)
    (hr : r∈rungBand (5*x) 5)
    (hj : JointPrivate (15*x) r t j l) :
    ∃ i, i∣j ∧ JointLargeStep (15*x) w r t i := by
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
  have h₃ : jointLength j≤jointLength (15*x/r) := by
    rcases (Nat.le_of_dvd (joint_debit_eq hr).2 hj.2.1).eq_or_lt with he|he
    · rw [he]
    exact (joint_length_drops hj.1 he hj.2.1).le
  have h₄ := Nat.mul_le_mul_right ((Nat.lcmUpto w).factorization t) h₃
  have h₅ := hj.2.2.2.2.2.2
  obtain ⟨i,hi,hdi,hg,hh⟩ := joint_above_level (b:=(L 3 5 x).factorization t)
    (w:=Nat.lcmUpto w) (t:=t) hj.1 (by omega)
  have hf (h : a i∣L 3 5 x) : False := Nat.not_lt_of_ge (joint_value_dvd (positive hi) ha h t) hg
  let u := (multiplier i).factorization t
  have hm := mul_pos_of_step hi
  have ht' := (prime_iff.mp ht).pow_dvd_iff_le_factorization (k:=u) hm.ne'
  have hv : t^u∣multiplier i := ht'.mpr (le_refl _)
  have h₆ := Nat.dvd_trans hdi hj.2.1
  refine ⟨i,hdi,hi,h₆,?_,?_,u,?_,hv,Nat.dvd_trans hv (Nat.dvd_trans ?_ (divides h₆))⟩
  · rw [show 15*x/3=5*x by omega]
    exact fun h=>hf (Nat.dvd_trans (divides h) (Nat.dvd_lcm_right ..))
  · rw [show 15*x/5=3*x by omega]
    exact fun h=>hf (Nat.dvd_trans (divides h) (Nat.dvd_lcm_left ..))
  · by_contra! h
    exact Nat.not_lt_of_ge (((prime_iff.mp ht).pow_dvd_iff_le_factorization hb.ne').mp
      (tie_lcm_dvd (Nat.pow_pos (prime_iff.mp ht).pos) h)) hh
  rw [←multiplier_eq hi]
  exact Nat.dvd_mul_right ..


def JointLines (x w : Nat) :=
  ∃ l g, JointFamily x (jointExclusion (15*x) w) l g ∧
    ∀ r∈l, ∃ j i,JointPrivate (15*x) r (g r) j l ∧ i∣j ∧ JointLargeStep (15*x) w r (g r) i

theorem JointFamily.lines {l : Finset Nat} {g : Nat → Nat}
    (hl : JointFamily x (jointExclusion (15*x) w) l g) (hx : 0<x) :
    JointLines x w := by
  refine ⟨l,g,hl,?_⟩
  intro r hr
  have h := hl.2.2.2.2 _ hr
  have hh := hl.2.2.1
  obtain ⟨j,hj⟩ := h.private_step hx (Nat.pow_pos (Nat.lcmUpto_pos _)) hh hr
  obtain ⟨i,hi,hg⟩ := h.large_below hx (hh hr) hj
  exact ⟨j,i,hj,hi,hg⟩

end A211384Rounding
#print axioms A211384Rounding.JointExclusive.large_below
#print axioms A211384Rounding.JointFamily.lines
