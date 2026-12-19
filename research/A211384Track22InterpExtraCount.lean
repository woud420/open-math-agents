import A211384Track22InterpExtraAllQ

/-!
# Paying for an arbitrary endpoint improvement with a square bound on the jump
-/
namespace A211384Rounding

variable {U R A D j m k b v z : Nat}

theorem interp_extra_count_small (hh : A^2≤D^2*U*b^2)
    (hu : 4*k^4*b^6≤U) (hv : U≤2*(k*b^2)*R) (hk : 0<k) (hb : 0<b) :
    k*A≤R*D := by
  have ht := Nat.pow_le_pow_left hv 2
  have hx : k^2*b^2*U≤R^2 := Nat.le_of_mul_le_mul_left
    (show 4*k^2*b^4*(k^2*b^2*U)≤4*k^2*b^4*R^2 by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.pow_two U,←Nat.mul_assoc] at ht
      have he : 4*k^2*b^4*(k^2*b^2*U)=4*k^4*b^6*U := by
        rw [show k^4=k^2*k^2 by rw [←Nat.pow_add],show b^6=b^4*b^2 by rw [←Nat.pow_add]]
        ac_rfl
      rw [he]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hu) ht)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk)) (Nat.pow_pos hb))
  apply Nat.le_of_not_lt
  intro hg
  have hi := Nat.pow_lt_pow_left hg (by decide : 2≠0)
  rw [Nat.mul_pow,Nat.mul_pow] at hi
  apply Nat.not_le_of_lt hi
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ hx))

theorem interp_extra_count_large (ha : m*U≤(j+1)*R) (hj : 0<j) (hu : 0<U)
    (hv : k*b^2≤v) (hh : A^2≤D^2*U*b^2)
    (ht : j*(2*v*(D+2))<m*A) (hA : 0<A) :
    k*A≤R*D := by
  have hl := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : D≤D+2))) ht
  have he := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl hu)
    (by rw [Nat.mul_right_comm m];exact Nat.mul_le_mul_right _ ha)
  have hs : v*U*D≤R*A := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*j)
    rw [Nat.mul_assoc (j+1)] at he
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.le_of_lt he)
      (Nat.mul_le_mul_right _ (by omega)))
  apply Nat.le_of_mul_le_mul_right _ hA
  rw [Nat.mul_assoc,←Nat.pow_two,Nat.mul_right_comm R]
  have hi := Nat.mul_le_mul_right D (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)) hs)
  rw [Nat.pow_two D] at hh
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hi)

end A211384Rounding
#print axioms A211384Rounding.interp_extra_count_small
#print axioms A211384Rounding.interp_extra_count_large
