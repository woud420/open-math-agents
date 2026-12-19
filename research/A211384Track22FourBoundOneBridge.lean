import A211384Track22FourBoundOneRange

/-!
# Transferring the square of one earlier ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.single_bridge (h : Prior n) (hx : 10000≤x) (hy : x≤y)
    (ht : 2*y+100≤t) (hu : t≤u) (hn : 2*u<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hh : Q 2 t≤b) (hg : Q 2 u≤b)
    (hs : y≤6*5^(k+1)*x) (hr : 2^(2*(k+2))*(t+1)≤u) :
    a y^2*a t≤b^((2*(k+1)+2)*2+1)*a u*a x^2 := by
  have h₁ := h.single_half hx hy ht (by omega) hc hf hh hs
  have h₂ := h.single_put (by omega) hr hn hg
  have h₃ := Nat.mul_le_mul_right (a t) (Nat.pow_le_pow_left h₁ 2)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul b,←Nat.pow_mul,Nat.mul_comm (k+2) 2] at h₃
  apply Nat.le_trans h₃
  rw [Nat.mul_right_comm, Nat.mul_assoc _ _ (a t), Nat.pow_succ b,
    Nat.mul_assoc _ b (a u)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)

theorem Prior.single_first (h : Prior n) (hx : 10000≤x) (hp : 1<p)
    (ht : 2*(p*x)+100≤y) (hn : 2*z<n) (hu : y≤z)
    (hc : Q 2 x≤b) (hf : Q 2 (p*x)≤b) (hh : Q 2 y≤b) (hg : Q 2 z≤b)
    (hs : p≤6*5^(k+1)) (hr : 2^(k+3)*(y+1)≤z) :
    Q 2 ((y+1)/2)*Q p x*a y≤b^(2*(k+1)+3)*a z := by
  have hv := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have h₁ := h.single_half hx hv ht (by omega) hc hf hh (Nat.mul_le_mul_right _ hs)
  rw [←quot p] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (positive (by omega))
  have h₃ := h.single_put (by omega) hr hn hg
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂))
  rw [Nat.mul_left_comm, Nat.mul_assoc, ←Nat.pow_succ',Nat.pow_succ b (2*(k+1)+2),
    Nat.mul_assoc _ b (a z)]
  exact Nat.mul_le_mul_left _ h₃

theorem single_cancel {D E F : Nat} (hy : 0<y) (hz : 0<z)
    (hr : F*Q p x*a y≤D*a z)
    (hs : a z^2*a (p*y)≤E*a (p*z)*a y^2) :
    F*(Q p x*Q p y)≤D*E*Q p z := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive hz) (positive hy))
  apply Nat.le_of_mul_le_mul_right _ (positive hy)
  have hh := Nat.mul_le_mul_right (a z) (Nat.mul_le_mul_right (a (p*y)) hr)
  have h₁ := Nat.mul_le_mul_left D hs
  rw [Nat.pow_two,Nat.pow_two] at h₁
  rw [←quot p z] at h₁
  rw [←quot p y] at hh
  rw [←quot p y] at h₁
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.single_bridge
#print axioms A211384Rounding.Prior.single_first
#print axioms A211384Rounding.single_cancel
