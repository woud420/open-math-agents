import A211384Track22FiniteGreedyOriginSeptDouble

/-!
# A growing deletion requirement and the price of exceptions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_sept_excess {Y R D X T : Nat}
    (hc : D^j*X*R^(d-2)≤b^j*Y^d) (hy : 0<Y) (hr : 0<R)
    (hd : Y^(2*k)<T^k*D) (hx : Y^3<T*X) :
    Y^(2*k*j+3)*R^(d-2)<T^(k*j+1)*b^j*Y^d := by
  have hh := Nat.pow_le_pow_left hd.le j
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul] at hh
  have he := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (Y^3) hh)
    (Nat.mul_lt_mul_of_pos_left hx (lt_of_lt_of_le (Nat.pow_pos hy) hh))
  rw [←Nat.pow_add] at he
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos hr))
  rw [Nat.pow_succ,Nat.mul_assoc (T^(k*j)*T)]
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ hc)

theorem origin_sept_boost {Y R D X T : Nat}
    (hc : D^j*X*R^(d-2)≤b^j*Y^d) (hy : T≤Y) (hb : 0<b) (ht : 0<T) (h₀ : 3≤d)
    (hd : Y^(2*k)<T^k*D) (hx : Y^3<T*X) (he : T^(d-2)*b^j≤R^(d-2)) :
    2*k*j+3<d := by
  have hr : 0<R := Nat.pos_of_ne_zero (by
    intro hh
    rw [hh, Nat.zero_pow (by omega : 0<d-2)] at he
    exact Nat.not_lt_of_ge he (Nat.mul_pos (Nat.pow_pos ht) (Nat.pow_pos hb)))
  have hv := origin_sept_excess hc (lt_of_lt_of_le ht hy) hr hd hx
  by_contra! hl
  have hi : k*j+1≤d-2+(2*k*j+3-d) := by rw [Nat.mul_assoc] at hl ⊢;omega
  apply Nat.not_le_of_gt hv
  calc
    T^(k*j+1)*b^j*Y^d ≤ T^(d-2+(2*k*j+3-d))*b^j*Y^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hi))
    _ = (T^(2*k*j+3-d)*Y^d)*(T^(d-2)*b^j) := by rw [Nat.pow_add];ac_rfl
    _ ≤ (Y^(2*k*j+3-d)*Y^d)*R^(d-2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy _)) he
    _ = Y^(2*k*j+3)*R^(d-2) := by rw [←Nat.pow_add,Nat.sub_add_cancel hl]

end A211384Rounding
#print axioms A211384Rounding.origin_sept_excess
#print axioms A211384Rounding.origin_sept_boost
