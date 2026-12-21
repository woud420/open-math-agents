import A211384Track22OrbitMixedWindow

/-!
# Retaining a common factor in a two-deletion bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_trim_pair {X Y P U V G T : Nat}
    (hx : 0<X) (hy : 0<Y) (hp : 0<P)
    (hi : 3≤ i) (ha : Y^2≤X) (hb : X^i*(U*V)≤Y^(i+1)*P)
    (hd : P∣T*X*(U*V/G)) (hh : G∣U*V) (ht : 0<T)
    (hu : 0<U) (hv : 0<V) :
    Y^(i-3)*G≤T := by
  have h₁ : P*G≤T*X*(U*V) := by
    have h₂ := Nat.mul_dvd_mul_right hd G
    rw [Nat.mul_assoc (T*X), Nat.div_mul_cancel hh] at h₂
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ht hx) (Nat.mul_pos hu hv)) h₂
  have h₃ := Nat.mul_le_mul_right (T*X) hb
  have h₄ := Nat.mul_le_mul_left (X^i) h₁
  have h₅ := Nat.pow_le_pow_left ha (i-1)
  rw [←Nat.pow_mul,show 2*(i-1)=i+1+(i-3) by omega,Nat.pow_add] at h₅
  have h₆ := Nat.mul_le_mul_right X h₅
  rw [←Nat.pow_succ,show (i-1).succ=i by omega] at h₆
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (n:=i+1) hy) hx) hp)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (P*G) h₆) (Nat.le_trans h₄ (Nat.le_trans
    (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ (Nat.le_of_eq (by ac_rfl))))))

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_pair
