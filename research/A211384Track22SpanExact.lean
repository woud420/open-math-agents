import A211384Track22SpanSquare

/-!
# A sharper bound at the successor of the repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.square_transfer_bound (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hl : 5≤r) (ho : t≠2) (hn : t*(r*r)<n)
    (hk : 0<k) (hm : k*a (r*r)≤m*a (r*r-1)) (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) :
    k*2*a r<m*a (r+1) := by
  have ht := h.square_transfer hr hs hl ho hn
  have hv := Nat.mul_le_mul_right (Q t r) hm
  rw [←quot t (r*r),he,Nat.mul_comm (Q t r)] at hh
  rw [Nat.mul_assoc,Nat.mul_assoc] at hv
  have hw := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh hk) hv)
    (positive (by omega : 0<r))
  rw [Nat.mul_assoc m,Nat.mul_assoc _ (Q t r),quot,←Nat.mul_assoc k] at hw
  have ha := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left m ht)
  rw [Nat.mul_assoc (k*2),Nat.mul_left_comm (k*2),Nat.mul_left_comm m] at ha
  exact Nat.lt_of_mul_lt_mul_left ha


theorem square_control (hr : IsPrime r) (hl : 5≤r) (hk : 0<k) (hh : k<r) :
    k*a (r*r)≤(k+1)*a (r*r-1) := by
  have ht := Nat.mul_le_mul_right r hl
  have hv := Nat.mul_lt_mul_of_pos_right hh (by omega : 0<r)
  have h₁ : k≤Q k r := by
    have h₂ := quotient_spacing (by omega : 0<r) (by decide : 0<1) (by omega : 1≤k)
    have h₃ := q_pos (by decide : 0<1) (by omega : 0<r)
    omega
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a r) h₁)
    (Nat.le_trans (Nat.le_of_eq (quot k r)) (term_mono (by omega : k*r≤r*r-1)))
  have he := step_le (by omega : 3≤r*r)
  have hc : cover r r r := by simpa only [Nat.pow_one] using hr.power_cover r 1
  rw [←pitch hr.large (by omega),modulus_repeated hr (by omega) hc,Nat.one_mul] at he
  have := Nat.mul_le_mul_left k he
  rw [Nat.mul_add] at this
  rw [Nat.add_mul,Nat.one_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.square_transfer_bound
#print axioms A211384Rounding.square_control
