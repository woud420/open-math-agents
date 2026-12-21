import A211384Track22FiniteGreedyOriginSevenResult

/-!
# Converting product bounds on a fixed set of short deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_short_loss (h : Peak p p z) :
    a (p*p*z)*a z<a (p*z)^2 := by
  have hp := h.pair.left.large
  have hz := h.base
  have hx := Nat.mul_lt_mul_of_pos_right ((value_top (by omega) (by omega)).mp h.loss)
    (positive (by omega : 0<z))
  unfold value at hx
  rw [Nat.mul_right_comm (Q p z),quot,←Nat.pow_two (a (p*z))] at hx
  exact hx

theorem origin_short_charge {P N X Y U : Nat}
    (h₁ : N*X<P^2) (h₂ : Y^3<36*X) (h₃ : U*X^3≤X^(k+1)*b)
    (hr : 0<b) (hc : P^(2*(k+1))*b≤N^(k+1)*(P*Y^j)) (hj : d+j=9) :
    U*Y^d<36^3*P := by
  have h₄ : b*X^(k+1)<P*Y^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P^(2*(k+1)))
    have h₅ := Nat.pow_lt_pow_left h₁ (by omega : k+1≠0)
    rw [←Nat.pow_mul] at h₅
    have h₆ : 0<P*Y^j := Nat.pos_of_mul_pos_left
      (lt_of_lt_of_le (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) h₅) hr) hc)
    rw [←Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hc)
      (lt_of_eq_of_lt (by rw [Nat.mul_right_comm,←Nat.mul_pow]) (Nat.mul_lt_mul_of_pos_right h₅ h₆))
  apply Nat.lt_of_mul_lt_mul_right (a:=Y^j)
  calc
    U*Y^d*Y^j = U*(Y^3)^3 := by rw [Nat.mul_assoc,←Nat.pow_add,hj];ring
    _ ≤ U*(36*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂.le _)
    _ = 36^3*(U*X^3) := by ring
    _ ≤ 36^3*(X^(k+1)*b) := Nat.mul_le_mul_left _ h₃
    _ = 36^3*(b*X^(k+1)) := by rw [Nat.mul_comm b]
    _ < 36^3*(P*Y^j) := Nat.mul_lt_mul_of_pos_left h₄ (by decide)
    _ = _ := by ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_short_loss
#print axioms A211384Rounding.origin_short_charge
