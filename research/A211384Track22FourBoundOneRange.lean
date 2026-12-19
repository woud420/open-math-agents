import A211384Track22FourBoundOneHalf

/-!
# Two scales for an ordered pair of low deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem single_pow (i : Nat) (hi : 6≤i) :
    105*2^(2*i+2)≤100*(6*5^(i-1)) := by
  induction hi with
  | refl => decide
  | step hi ih =>
    rename_i i
    change 6≤i at hi
    rw [show 2*(i+1)+2=2*i+2+2 by omega,Nat.pow_add,show i+1-1=i-1+1 by omega,
      Nat.pow_succ 5]
    omega

theorem single_pow_large (i : Nat) (hi : 13≤i) :
    105*2^(2*i+2)≤100*(6*5^(i-2)) := by
  induction hi with
  | refl => decide
  | step hi ih =>
    rename_i i
    change 13≤i at hi
    rw [show 2*(i+1)+2=2*i+2+2 by omega,Nat.pow_add,show i+1-2=i-2+1 by omega,
      Nat.pow_succ 5]
    omega

theorem single_bounds (hy : 10000≤y) (hi : 13≤i) (he : z≤2^(i+1)*(y+1))
    (hr : p*(y*y)≤z*z) :
    z≤6*5^(i/2-2+1)*y ∧ p≤6*5^(i-3+1) := by
  have hc := Nat.mul_le_mul_left (2^(i+1)) (show 100*(y+1)≤105*y by omega)
  rw [Nat.mul_left_comm _ 100,Nat.mul_left_comm _ 105,←Nat.mul_assoc 105] at hc
  have hv := Nat.pow_le_pow_of_le (by decide : 1<2) (show i+1≤2*(i/2)+2 by omega)
  have hh := Nat.mul_le_mul_right y (Nat.le_trans (Nat.mul_le_mul_left 105 hv)
    (single_pow _ (by omega : 6≤i/2)))
  rw [Nat.mul_assoc 100] at hh
  refine ⟨by rw [show i/2-2+1=i/2-1 by omega];omega,?_⟩
  have hz := Nat.le_trans hr (Nat.mul_le_mul he he)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,show i+1+(i+1)=2*i+2 by omega] at hz
  have h₁ := Nat.mul_le_mul (show 100*(y+1)≤101*y by omega)
    (show 100*(y+1)≤101*y by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 101] at h₁
  have h₂ := Nat.mul_le_mul (single_pow_large i hi) (Nat.le_refl (y*y))
  rw [Nat.mul_assoc,Nat.mul_assoc 100] at h₂
  have h₃ := Nat.mul_le_mul_left (2^(2*i+2)) h₁
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ (101*101)] at h₃
  rw [show i-3+1=i-2 by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0<y) (by omega : 0<y))
  omega

end A211384Rounding
#print axioms A211384Rounding.single_pow
#print axioms A211384Rounding.single_pow_large
#print axioms A211384Rounding.single_bounds
