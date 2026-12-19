import A211384Track22FourBoundOnePay

/-!
# A fractional power threshold for squaring the smaller quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.single_square (h : Prior n) (hx : 10000≤x) (hy : x≤y)
    (ht : 2*y+100≤p*x) (hn : 2*(p*y)<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hh : Q 2 (p*x)≤b) (hg : Q 2 (p*y)≤b)
    (hs : 524288*(p*x)^5*x≤y^6) :
    Q p x^2≤b^(5*p+7)*Q p y := by
  have hu := Nat.mul_le_mul_left p hy
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<x)) hc
  have h₁ := single_sizes (by omega) hy (by omega : y≤p*x) hs
  obtain ⟨i,hi,h₂,h₃⟩ := single_width (by decide : 1<5) (by decide : 1<6)
    (by omega : y≤p*x) (by omega)
  obtain ⟨j,hj,h₄,h₅⟩ := single_width (by decide : 1<3) (by decide : 1<4)
    hu (by omega)
  have hi' : 0<i := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,Nat.pow_zero,Nat.mul_one] at h₂
    omega
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  subst i
  have ha := h.single_half hx hy ht (by omega) hc hf hh h₂
  have hv := h.single_cube (by omega) ht (by omega) hf hh h₄
  have hw := h.single_put (by omega) (single_pack_size hx (by omega) hy hs h₃ h₅) hn hg
  apply Nat.le_trans (single_product (by omega) (by omega) rfl rfl ha hv hw)
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.single_square
