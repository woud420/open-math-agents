import A211384Track22FourBoundOneUpper

/-!
# Choosing two powers at a prescribed ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem single_width (hi : 1<m) (hj : 1<r) (hu : y≤p*x)
    (hb : r*x≤m*y) :
    ∃ i, i≤p ∧ y≤r*m^i*x ∧ r*m^i*x≤m*y := by
  have hh : p≤r*m^p := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_trans
    (Nat.pow_le_pow_left hi _) (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨i,he,hf⟩ := least_of_exists (P:=fun i=>y≤r*m^i*x)
    ⟨p,Nat.le_trans hu (Nat.mul_le_mul_right _ hh)⟩
  refine ⟨i,Nat.le_of_not_lt (fun hl=>hf p hl (Nat.le_trans hu
    (Nat.mul_le_mul_right _ hh))),he,?_⟩
  cases i with
  | zero => simpa using hb
  | succ i =>
    have hm := Nat.le_of_lt (Nat.lt_of_not_ge (hf i (by omega)))
    rw [Nat.pow_succ',Nat.mul_left_comm r m, Nat.mul_assoc m]
    exact Nat.mul_le_mul_left _ hm

theorem single_sizes (hx : 0<x) (hy : x≤y) (ht : y≤t)
    (hs : 524288*t^5*x≤y^6) : 30*x≤y := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<y) (n:=5))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left 30 (Nat.mul_le_mul_right x
    (Nat.pow_le_pow_left ht 5)))
  rw [Nat.pow_succ y, Nat.mul_assoc] at hs
  omega

theorem single_five_cost (hh : 6*5^i*x≤5*y) :
    (2^(2*(i+1)))^22*(6*x)^19≤(25*y)^19 := by
  have he := Nat.pow_le_pow_left (by decide : 4^22≤5^19) (i+1)
  rw [Nat.pow_mul,←Nat.pow_mul, Nat.mul_comm (i+1) 22,Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [←Nat.pow_mul, Nat.mul_comm 19,Nat.pow_mul,←Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.pow_succ']
  rw [Nat.mul_assoc] at hh
  rw [Nat.mul_assoc,Nat.mul_left_comm (5^i) 6]
  omega

theorem single_three_cost (hh : 4*3^j*y≤3*t) :
    (2^(j+1))^22*(4*y)^14≤(9*t)^14 := by
  have he := Nat.pow_le_pow_left (by decide : 2^22≤3^14) (j+1)
  rw [←Nat.pow_mul,Nat.mul_comm (j+1) 22,Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [←Nat.pow_mul, Nat.mul_comm 14,Nat.pow_mul,←Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.pow_succ']
  rw [Nat.mul_assoc] at hh
  rw [Nat.mul_assoc,Nat.mul_left_comm (3^j) 4]
  omega

end A211384Rounding
#print axioms A211384Rounding.single_width
#print axioms A211384Rounding.single_sizes
#print axioms A211384Rounding.single_five_cost
#print axioms A211384Rounding.single_three_cost
