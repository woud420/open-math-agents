import A211384Track22SpanNext

/-!
# The square predecessor dominates the square of the prime term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.square_predecessor (h : Prior n) (hr : IsPrime r)
    (hl : 24≤r) (hn : r*r<n) :
    2*a r*a r≤a (r*r-1) := by
  have hv := Nat.mul_le_mul_right r hl
  have h₁ := Nat.mul_le_mul_right (a (r-1))
    (h.step_six (by omega : 23≤r-1) (by omega))
  have h₂ := Nat.mul_le_mul_right (a (r+1))
    (h.step_six (by omega : 23≤r+1) (by omega))
  rw [quot] at h₁ h₂
  have ho := odd_prime_not_even hr (by omega)
  have he : (r-1)/2*((r+1)/2*4)=r*r-1 := by
    rw [show (r-1)/2*((r+1)/2*4)=((r-1)/2*2)*((r+1)/2*2) by
      rw [show 4=2*2 by decide];ac_rfl,show (r-1)/2*2=r-1 by omega,show (r+1)/2*2=r+1 by omega]
    rw [←Nat.pow_two,←square_split hr.large]
  have hh := h.product (by omega : 0<(r-1)/2) (by omega : 0<(r+1)/2) (by decide : 1<4)
    (by omega) (by omega)
  rw [he,show (r-1)/2*4=2*(r-1) by omega,show (r+1)/2*4=2*(r+1) by omega,
    show a 4=6 by decide] at hh
  have ht := prime_ratio hr (by omega)
  have hu := term_mono (by omega : r≤r+1)
  have hk := Nat.le_trans (Nat.mul_le_mul (by omega : 2*a r≤a (2*(r-1)))
    (by omega : 6*a r≤a (2*(r+1)))) hh
  rw [←Nat.mul_assoc,Nat.mul_right_comm _ 6] at hk
  exact Nat.le_of_mul_le_mul_right hk (by decide)

theorem square_shortfall (hh : 2*x*x≤y)
    (hv : 2*y*x<(y+x)*u) : 2*x≤u := by
  apply Nat.le_of_not_lt
  intro hu
  have h₁ := Nat.mul_le_mul_left (y+x) (by omega : u+1≤2*x)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul y x (2*x),Nat.mul_left_comm y 2,Nat.mul_left_comm x 2,
    ←Nat.mul_assoc,←Nat.mul_assoc] at h₁
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.square_predecessor
#print axioms A211384Rounding.square_shortfall
