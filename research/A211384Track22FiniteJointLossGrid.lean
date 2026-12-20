import A211384Track22FiniteJointLossExtra

/-!
# Originating from one common prime power forces both rows and their intersection to be large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointBase (p q z c d : Nat) :=
  c*jointWeak p q z c d*jointWeak q p z c d

def jointFee (p q z k c d : Nat) :=
  let b := jointBase p q z c d
  jointCharge p q z k b*b

def jointCost (p q z k c d : Nat) :=
  jointFee p q z k c d*(jointFar p z*jointFar q z)

theorem joint_base_dvd (p q z c d : Nat) :
    c∣jointBase p q z c d :=
  Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

theorem joint_cost_dvd (p q z k c d : Nat) :
    c∣jointCost p q z k c d :=
  Nat.dvd_trans (joint_base_dvd p q z c d)
    (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..))

theorem joint_grid (hp : 0<p) (hq : 0<q) (hz : 1<z)
    (hr : r∈jointFront p z) (hs : s∈jointFront q z)
    (he : ¬jointCell p q z r s∣jointCost p q z k c d) :
    (z<jointRow p q z c r^k ∧ r^d<jointRow p q z c r) ∧
    (z<jointRow q p z c s^k ∧ s^d<jointRow q p z c s) ∧
    r*s<jointNet p q z c r s^k := by
  let b := jointBase p q z c d
  have hh : ¬jointNet p q z b r s∣jointCharge p q z k b := by
    intro ht
    exact he (Nat.dvd_mul_right_of_dvd ((residual_spec (joint_cell_pos hp hq
      (joint_front_mem hr).1 (joint_front_mem hs).1)).mp ht) _)
  have h₂ : c*jointWeak q p z c d∣b := by
    unfold b jointBase
    rw [Nat.mul_right_comm]
    exact Nat.dvd_mul_right ..
  refine ⟨joint_transfer hp hq hr hz (Nat.dvd_mul_right _ (jointWeak q p z c d)) ?_,
    joint_transfer hq hp hs hz h₂ ?_,lt_of_lt_of_le ?_ (Nat.pow_le_pow_left
      (Nat.le_of_dvd (joint_net_pos hp hq hr hs) (joint_net_mono hp hq hr hs (joint_base_dvd p q z c d))) _)⟩
  · by_contra! h₁
    apply hh
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_right_of_dvd
    exact Nat.dvd_trans (joint_net_row hs) (Nat.dvd_trans
      (joint_low_dvd (g:=fun _=>z) h₁)
      (Finset.dvd_prod_of_mem (jointLow (jointRow p q z b) (fun _=>z) k) hr))
  · by_contra! h₁
    apply hh
    rw [joint_net_swap]
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.dvd_trans (joint_net_row hr) (Nat.dvd_trans
      (joint_low_dvd (g:=fun _=>z) h₁)
      (Finset.dvd_prod_of_mem (jointLow (jointRow q p z b) (fun _=>z) k) hs))
  by_contra! h₁
  apply hh
  apply Nat.dvd_mul_left_of_dvd
  let f := fun r=>jointLow (jointNet p q z b r) (r*·) k
  exact Nat.dvd_trans (joint_low_dvd (g:=(r*·)) h₁)
    (Nat.dvd_trans (Finset.dvd_prod_of_mem (f r) hs)
      (Finset.dvd_prod_of_mem (fun r=>∏ s∈jointFront q z,f r s) hr))

end A211384Rounding
#print axioms A211384Rounding.joint_base_dvd
#print axioms A211384Rounding.joint_cost_dvd
#print axioms A211384Rounding.joint_grid
