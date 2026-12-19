import A211384Track22WideApart

/-!
# Comparing a repeated prime with the two neighbors of its square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem square_margin (hr : IsPrime r) (hl : 5≤r) :
    4*a (r*r)≤5*a (r*r-1) := by
  have ht := Nat.mul_le_mul_right r hl
  have h₁ := joint_double (by omega : 0<r)
  have h₂ := joint_double (by omega : 0<2*r)
  have h₃ := term_mono (by omega : 2*(2*r)≤r*r-1)
  have he := step_le (by omega : 3≤r*r)
  have hc : cover r r r := by simpa only [Nat.pow_one] using hr.power_cover r 1
  rw [←pitch hr.large (by omega),modulus_repeated hr (by omega) hc,Nat.one_mul] at he
  omega

theorem Prior.square_transfer (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hl : 5≤r) (ho : t≠2) (hn : t*(r*r)<n) :
    a (r*r-1)*a (t*r)≤a (t*(r*r)-1)*a (r+1) := by
  have ht := hs.large
  have hv := Nat.mul_le_mul_right r hl
  have he : (r-1)*(r+1)=r*r-1 := by rw [←Nat.pow_two,←square_split hr.large]
  have hf : (r-1)*(t*(r+1))≤t*(r*r)-1 := by
    rw [Nat.mul_left_comm,he,Nat.mul_sub_one]
    omega
  have hh := h.product (by omega : 0<r-1) (by omega : 0<t) (by omega : 1<r+1)
    (.inr (odd_prime_not_even hs (by omega))) (by omega)
  rw [he] at hh
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left t (Nat.le_succ r))))
    (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono hf)))

theorem Prior.square_neighbor_jump (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hl : 5≤r) (ho : t≠2) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) :
    8*a r<5*a (r+1) := by
  have ht := h.square_transfer hr hs hl ho hn
  have hv := Nat.mul_le_mul_right (Q t r) (square_margin hr hl)
  rw [←quot t (r*r),he,Nat.mul_comm (Q t r)] at hh
  rw [Nat.mul_assoc,Nat.mul_assoc] at hv
  have hw := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh (by decide : 0<4)) hv)
    (positive (by omega : 0<r))
  rw [Nat.mul_assoc 5,Nat.mul_assoc _ (Q t r),quot,←Nat.mul_assoc 4] at hw
  have ha := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left 5 ht)
  rw [Nat.mul_assoc (4*2),Nat.mul_left_comm (4*2),Nat.mul_left_comm 5] at ha
  exact Nat.lt_of_mul_lt_mul_left ha

end A211384Rounding
#print axioms A211384Rounding.square_margin
#print axioms A211384Rounding.Prior.square_transfer
#print axioms A211384Rounding.Prior.square_neighbor_jump
