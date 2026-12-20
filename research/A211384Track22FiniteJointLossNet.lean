import A211384Track22FiniteJointLossCore

/-!
# Sharing a denominator after paying any permitted multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointNet (p q z b r s : Nat) := residual (jointCell p q z r s) b

def jointRow (p q z b r : Nat) :=
  (jointFront q z).lcm (jointNet p q z b r)

theorem joint_net_swap (p q z b r s : Nat) :
    jointNet p q z b r s=jointNet q p z b s r := by
  unfold jointNet
  rw [joint_cell_swap]

theorem joint_front_mem (hr : r∈jointFront p z) :
    r∈z.primeFactors ∧ r≤p^jointLevel p z ∧ r≠p :=
  Finset.mem_filter.mp hr

theorem joint_net_pos (hp : 0<p) (hq : 0<q)
    (hr : r∈jointFront p z) (hs : s∈jointFront q z) : 0<jointNet p q z b r s :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (joint_cell_pos hp hq
    (joint_front_mem hr).1 (joint_front_mem hs).1)

theorem joint_net_row (hs : s∈jointFront q z) :
    jointNet p q z b r s∣jointRow p q z b r :=
  Finset.dvd_lcm hs

theorem joint_net_fee (hp : 0<p) (hq : 0<q)
    (hr : r∈jointFront p z) (hs : s∈jointFront q z) :
    jointNet p q z b r s ∣ residual (spanRisePart p z r) (Q p (q*(z/s))*b) := by
  have ht := (joint_front_mem hr).1
  have hu := (joint_front_mem hs).1
  have hh : 0<spanRisePart p z r := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hp (tie_mass_div ht).1))
  rw [residual_cancel hh]
  exact corner_restrict (joint_cell_pos hp hq ht hu)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hh) (joint_cell_dvd hp hq ht hu) (Nat.dvd_refl _)

theorem joint_row_dvd (hp : 0<p) (hq : 0<q) (hr : r∈jointFront p z) :
    jointRow p q z b r ∣ residual (spanRisePart p z r) b := by
  have ht := (joint_front_mem hr).1
  have hh : 0<spanRisePart p z r := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hp (tie_mass_div ht).1))
  apply Finset.lcm_dvd
  intro s hs
  exact Nat.dvd_trans (joint_net_fee hp hq hr hs)
    (corner_restrict hh hh (Nat.dvd_refl _) (Nat.dvd_mul_left ..))

theorem joint_row_pos (hp : 0<p) (hq : 0<q) (hr : r∈jointFront p z) :
    0<jointRow p q z b r :=
  Nat.pos_of_dvd_of_pos (joint_row_dvd hp hq hr)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.pos_of_dvd_of_pos (residual_dvd ..)
        (positive (Nat.mul_pos hp (tie_mass_div (joint_front_mem hr).1).1))))

theorem joint_row_loss (hp : 0<p) (hq : 0<q) (hz : 0<z) (hr : r∈jointFront p z) :
    jointRow p q z b r∣residual (requirement p q z) b := by
  apply Finset.lcm_dvd
  intro s hs
  have ht := (joint_front_mem hr).1
  have hu := (joint_front_mem hs).1
  exact corner_restrict (joint_cell_pos hp hq ht hu)
    (requirement_pos hp hq hz)
    (corner_raw_need hp hq hz (joint_index ht) (joint_index hu)) (Nat.dvd_refl _)

end A211384Rounding
#print axioms A211384Rounding.joint_net_swap
#print axioms A211384Rounding.joint_net_fee
#print axioms A211384Rounding.joint_row_dvd
#print axioms A211384Rounding.joint_row_pos
#print axioms A211384Rounding.joint_row_loss
