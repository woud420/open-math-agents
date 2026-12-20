import A211384Track22FiniteJointLossRow

/-!
# Aggregate cost of clearing all small cells and rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLowCost (p q z k b : Nat) :=
  ∏ r∈z.primeFactors,∏ s∈z.primeFactors,jointLow (jointNet p q z b r) (r*·) k s

theorem joint_low_cost_pos (hp : 0<p) (hq : 0<q) :
    0<jointLowCost p q z k b :=
  Finset.prod_pos fun _ hr=>Finset.prod_pos fun _ hs=>joint_low_pos
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (joint_cell_pos hp hq hr hs))

theorem joint_low_cost_bound (hz : 0<z) :
    jointLowCost p q z k b^k≤z^z.primeFactors.card*z^z.primeFactors.card := by
  have hu : ∀ r∈z.primeFactors, 0<r := fun _ hr=>
    (Nat.mem_primeFactors.mp hr).1.pos
  have hv : ∀ s∈z.primeFactors, 0<s := fun _ hs=>
    (Nat.mem_primeFactors.mp hs).1.pos
  have hm : jointLowCost p q z k b^k≤∏ r∈z.primeFactors,∏ s∈z.primeFactors,r*s := by
    rw [jointLowCost,←Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro r hr
    rw [←Finset.prod_pow]
    exact Finset.prod_le_prod' fun s hs=>joint_low_bound (Nat.mul_pos (hu _ hr) (hv _ hs))
  apply le_trans hm
  have h₁ : ∀ r : Nat, (∏ s∈z.primeFactors,r*s)=r^(z.primeFactors).card*(∏ s∈z.primeFactors,s) := by
    intro r
    rw [Finset.prod_mul_distrib (f:=fun _=>r) (g:=fun s=>s),Finset.prod_const]
  simp_rw [h₁]
  rw [Finset.prod_mul_distrib (f:=fun r=>r^(z.primeFactors).card)
    (g:=fun _=>∏ s∈z.primeFactors,s),Finset.prod_const,Finset.prod_pow]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)) _)
    (Nat.pow_le_pow_left (Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)) _)



def jointTax (p q z c u v : Nat) :=
  c*((jointBadCost p q z c u v*jointBadCost q p z c u v)*jointLowCost p q z v c)

theorem joint_tax_pos (hp : 0<p) (hq : 0<q) (hc : 0<c) :
    0<jointTax p q z c u v :=
  Nat.mul_pos hc (Nat.mul_pos (Nat.mul_pos (joint_bad_pos hp hq) (joint_bad_pos hq hp))
    (joint_low_cost_pos hp hq))

theorem joint_tax_bound (hz : 0<z) :
    jointTax p q z c u v^v ≤ (c*z^u*z^u)^v*(z^(2*z.primeFactors.card))^2 := by
  rw [jointTax,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
    (joint_bad_bound hz) (joint_bad_bound hz)) (joint_low_cost_bound hz)))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two,Nat.pow_two]
  exact Nat.le_of_eq (by ring)

end A211384Rounding
#print axioms A211384Rounding.joint_low_cost_bound
#print axioms A211384Rounding.joint_tax_pos
#print axioms A211384Rounding.joint_tax_bound
