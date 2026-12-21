import A211384Track22CofaceTailProfit

/-!
# Including the reduced top numerator in the cost of a set of rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_cost {B Y E J P D C U : Nat}
    (hY : Y<2*(J+1)) (hP : P^4≤Y)
    (hB : J*E<P*P*B*D) (hU : 1≤U)
    (hC : (2*B*(C*(U*U)))^2≤Y) :
    C*U*E<D := by
  apply Nat.lt_of_not_ge
  intro hn
  have ha : (P*P)^2≤Y := by rw [←Nat.pow_two,←Nat.pow_mul];exact hP
  have hv := Nat.mul_le_mul ha hC
  rw [←Nat.mul_pow,←Nat.pow_two Y] at hv
  have hm := show P*P*(2*B*(C*(U*U)))≤Y from Nat.le_of_not_gt (fun he=>Nat.not_lt_of_ge hv
    (Nat.pow_lt_pow_left he (by decide : (2:Nat)≠0)))
  have hf : 2*1*(P*P*B*(C*U))≤Y := by
    apply Nat.le_trans _ hm
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hU))
    exact Nat.le_of_eq (by ac_rfl)
  have hh : J<P*P*B*(C*U) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=E)
    rw [Nat.mul_assoc (P*P*B)]
    exact Nat.lt_of_lt_of_le hB (Nat.mul_le_mul_left _ hn)
  omega

end A211384Rounding
#print axioms A211384Rounding.mirror_cost
