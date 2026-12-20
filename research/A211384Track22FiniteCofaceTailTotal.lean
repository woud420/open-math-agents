import A211384Track22FiniteCofaceTailRate
import A211384Track22FiniteJointLossTagDescent

/-!
# Estimating the combined row weight and the common allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tail_weight_bound (hz : 0<z) (p : Nat) :
    (∏ r∈tailFront p z,tailWeight z r) ≤ tailRate z^z.primeFactors.card*z^tailGoal z := by
  unfold tailWeight
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow]
  have hl : tailFront p z⊆z.primeFactors := Finset.filter_subset _ _
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Finset.card_le_card hl))
    (Nat.pow_le_pow_left (Nat.le_of_dvd hz (Nat.dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hl) (Nat.prod_primeFactors_dvd z))) _)

def tailTotal (p q z b d c : Nat) :=
  2*jointTagBill z b d*cutCost c (tailWeight z) (tailWeight z) (tailFront p z) (tailFront q z)

theorem tail_total_bound (hz : 1<z) (hh : 16≤jointBits z)
    (hb : b≤2^(10*tailGoal z)) (hd : d≤z^tailGoal z) (hc : c≤z^tailGoal z) :
    tailTotal p q z b d c ≤ 2^(1+2*jointLog z*(34*tailGoal z)+2*(jointLog z/25000)*z.primeFactors.card) := by
  have hw := (tail_width hz (by omega)).2.2.1
  have hu := joint_tag_poly hz hb (c:=1) (by rwa [Nat.one_mul] : d≤1*z^tailGoal z)
  rw [Nat.one_mul] at hu
  unfold tailTotal cutCost
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu)
    (Nat.mul_le_mul hc (Nat.mul_le_mul (tail_weight_bound (by omega) p) (tail_weight_bound (by omega) q))))
  rw [show ∀ a u v m : Nat, 2*a*(u*(v*m*(v*m)))=2*(a*u*m*m)*(v*v) by
    intros;ring,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,
    show tailGoal z+3*(10*tailGoal z)+tailGoal z+tailGoal z+tailGoal z=34*tailGoal z by omega]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hw _)))
  unfold tailRate
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_succ',←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc 2 (jointLog z/25000),Nat.two_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.tail_weight_bound
#print axioms A211384Rounding.tail_total_bound
