import A211384Track22FiniteTieFundLight

/-!
# At most one prime deletion lies below the cube root
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_tiny_separated (hx : 0<x) (hi : Removed p x i) (hj : Removed p x j)
    (hne : i≠j) (hc : i^3<x) :
    x*(2*i)^3≤(2*j)^3 := by
  obtain ⟨r,hr,_,he⟩ := hi
  have hi' := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  have h₁ := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hj.dvd hx)
    (hj.divides_other hr he hne.symm hx)
  have h₂ := Nat.mul_le_mul_left i h₁
  rw [Nat.mul_comm i r,←he] at h₂
  have h₄ : x*i^3≤j^3 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hi' (n:=3))
    rw [show i^3*(x*i^3)=i^3*x*i^3 by ac_rfl]
    apply Nat.le_trans _ (Nat.pow_le_pow_left h₂ 3 |>.trans_eq (Nat.mul_pow ..))
    rw [pow_succ x 2,pow_two]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_of_lt hc))
      (Nat.le_of_lt hc)) (Nat.le_of_eq rfl)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h₄

theorem tie_tiny_unique (hx : 0<x) (hi : Removed p x i) (hj : Removed p x j)
    (hc : i^3<x) (hd : j^3<x) : i=j := by
  by_contra! hne
  have hv := tie_tiny_separated hx hi hj hne hc
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm] at hv
  have hi' := Nat.pos_of_dvd_of_pos hi.dvd hx
  have hh := Nat.le_of_mul_le_mul_left hv (by decide : 0<2^3)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_mul_of_pos_right x (Nat.pow_pos hi')) hh) hd

theorem tie_tiny_top (hx : 6≤x) (hc : i^3<x) : x*(2*i)^3≤(2*(x-1))^3 := by
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm]
  refine Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hc)) ?_)
  have h₁ := Nat.pow_le_pow_left (by omega : x≤2*(x-1)) 2
  rw [Nat.mul_pow] at h₁
  rw [←Nat.pow_two,Nat.pow_succ]
  exact Nat.le_trans h₁ (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..))
    (Nat.mul_le_mul_left _ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.tie_tiny_separated
#print axioms A211384Rounding.tie_tiny_unique
#print axioms A211384Rounding.tie_tiny_top
