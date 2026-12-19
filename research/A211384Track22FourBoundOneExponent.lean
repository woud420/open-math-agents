import A211384Track22FourBoundOneSizes

/-!
# The two costs fit the terminal power of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem single_exponent_aux (hy : 0<y) (ht : y≤t)
    (hs : 524288*t^5*x≤y^6) :
    524288^3*(t^14*x^3)≤y^17 := by
  apply Nat.le_of_mul_le_mul_left _ hy
  have hh := Nat.pow_le_pow_left hs 3
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hh
  apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
  rw [←Nat.pow_succ']
  apply Nat.le_trans _ hh
  rw [Nat.mul_left_comm,←Nat.mul_assoc t,←Nat.pow_succ']
  exact Nat.le_of_eq (by rw [Nat.mul_assoc])

set_option maxHeartbeats 400000
theorem single_exponent_price (hy : 0<y)
    (ha : u^22*(6*x)^19≤(25*y)^19)
    (hb : v^22*(4*y)^14≤(9*t)^14)
    (hc : 524288^3*(t^14*x^3)≤y^17) :
    1001*(u*v*x)≤1000*y := by
  have hk : 1001^22*25^19*9^14≤1000^22*6^19*4^14*524288^3 := by decide
  rw [Nat.mul_pow,Nat.mul_pow] at ha hb
  have h₁ := Nat.mul_le_mul_right (1001^22*x^3) (Nat.mul_le_mul ha hb)
  have h₂ := Nat.mul_le_mul hk (Nat.le_refl (y^19*(t^14*x^3)))
  have h₃ := Nat.mul_le_mul_left (1000^22*6^19*4^14*y^19) hc
  apply (Nat.pow_le_pow_iff_left (by decide : 22≠0)).mp
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (by decide : 0<6^19*4^14) (Nat.pow_pos hy (n:=14)))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow 1000]
  have he : x^22=x^19*x^3 := (Nat.pow_add x 19 3)
  have hf : y^22*y^14=y^19*y^17 := by rw [←Nat.pow_add,←Nat.pow_add]
  rw [he]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₁ _)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₂ _)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ _)
  rw [show 1000^22*6^19*4^14*y^19*y^17=1000^22*6^19*4^14*(y^19*y^17) by ac_rfl,←hf]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.single_exponent_aux
#print axioms A211384Rounding.single_exponent_price
