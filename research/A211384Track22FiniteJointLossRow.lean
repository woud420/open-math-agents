import A211384Track22FiniteJointLossUnrestricted

/-!
# Charging all prime rows even on the unrestricted side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointAll (p q z c r : Nat) :=
  z.primeFactors.lcm (jointNet p q z c r)

theorem joint_all_member (hs : s∈z.primeFactors) :
    jointNet p q z c r s∣jointAll p q z c r :=
  Finset.dvd_lcm hs

theorem joint_all_span (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors) :
    jointAll p q z c r∣residual (spanRisePart p z r) c := by
  have hh : 0<spanRisePart p z r := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hp (tie_mass_div hr).1))
  apply Finset.lcm_dvd
  intro s hs
  exact corner_restrict (joint_cell_pos hp hq hr hs) hh
    (Nat.dvd_trans (joint_cell_dvd hp hq hr hs) (residual_dvd ..)) (Nat.dvd_refl _)

theorem joint_all_loss (hp : 0<p) (hq : 0<q) (hz : 0<z) (hr : r∈z.primeFactors) :
    jointAll p q z c r∣residual (requirement p q z) c := by
  apply Finset.lcm_dvd
  intro s hs
  exact corner_restrict (joint_cell_pos hp hq hr hs) (requirement_pos hp hq hz)
    (corner_raw_need hp hq hz (joint_index hr) (joint_index hs)) (Nat.dvd_refl _)

theorem joint_all_pos (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors) :
    0<jointAll p q z c r :=
  Nat.pos_of_dvd_of_pos (joint_all_span hp hq hr)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.pos_of_dvd_of_pos (residual_dvd ..)
        (positive (Nat.mul_pos hp (tie_mass_div hr).1))))

def jointBad (p q z c u v : Nat) :=
  z.primeFactors.filter (fun r=>jointAll p q z c r≤r^u ∨ jointAll p q z c r^v≤z)

def jointBadCost (p q z c u v : Nat) :=
  ∏ r∈jointBad p q z c u v, jointAll p q z c r

theorem joint_bad_pos (hp : 0<p) (hq : 0<q) :
    0<jointBadCost p q z c u v :=
  Finset.prod_pos fun _ hr=>joint_all_pos hp hq (Finset.mem_filter.mp hr).1

theorem joint_bad_bound (hz : 0<z) :
    jointBadCost p q z c u v^v≤(z^u)^v*z^z.primeFactors.card := by
  let l := jointBad p q z c u v
  have hl : l⊆z.primeFactors := Finset.filter_subset _ _
  have he : jointBadCost p q z c u v^v≤∏ r∈l,(r^u)^v*z := by
    rw [jointBadCost,←Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with h|h
    · exact le_trans (Nat.pow_le_pow_left h _) (Nat.le_mul_of_pos_right _ hz)
    exact le_trans h (Nat.le_mul_of_pos_left _ (Nat.pow_pos
      (Nat.pow_pos (Nat.mem_primeFactors.mp (hl hr)).1.pos)))
  have hr := Nat.le_of_dvd hz (Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hl) (Nat.prod_primeFactors_dvd z))
  rw [Finset.prod_mul_distrib (f:=fun r=>(r^u)^v) (g:=fun _=>z),
    Finset.prod_const,Finset.prod_pow,Finset.prod_pow] at he
  exact le_trans he (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hr _) _)
    (Nat.pow_le_pow_right hz (Finset.card_le_card hl)))

end A211384Rounding
#print axioms A211384Rounding.joint_all_span
#print axioms A211384Rounding.joint_all_loss
#print axioms A211384Rounding.joint_bad_pos
#print axioms A211384Rounding.joint_bad_bound
