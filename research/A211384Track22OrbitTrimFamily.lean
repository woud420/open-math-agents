import A211384Track22OrbitMixedWindow

/-!
# Exact cancellation for a family of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_trim_family {X Y P U G T : Nat}
    (hy : 0<Y) (hp : 0<P)
    (hi : k+2≤ i) (ha : Y^2≤X) (hb : X^i*U≤Y^(i+k)*P)
    (hd : P*G≤T*X*U) :
    Y^(i-(k+2))*G≤T := by
  have hx := Nat.lt_of_lt_of_le (Nat.pow_pos hy) ha
  have h₃ := Nat.mul_le_mul_right (T*X) hb
  have h₄ := Nat.mul_le_mul_left (X^i) hd
  have h₅ := Nat.pow_le_pow_left ha (i-1)
  rw [←Nat.pow_mul,show 2*(i-1)=i+k+(i-(k+2)) by omega,Nat.pow_add] at h₅
  have h₆ := Nat.mul_le_mul_right X h₅
  rw [←Nat.pow_succ,show (i-1).succ=i by omega] at h₆
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (n:=i+k) hy) hx) hp)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (P*G) h₆) (Nat.le_trans h₄ (Nat.le_trans
    (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ (Nat.le_of_eq (by ac_rfl))))))

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_family
