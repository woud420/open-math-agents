import A211384Track22InterpShiftTwo

/-!
# Five possible steps at a doubled square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Propagate any local ratio bound through a fixed number of consecutive steps. -/
theorem shift_chain (b c x j : Nat) (hh : ∀ i, x<i → i≤x+j → b*a i≤c*a (i-1)) :
    b^j*a (x+j)≤c^j*a x := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have hi := hh (x+j+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hi
    have ht := ih (fun i hl hu=>hh i hl (by omega))
    rw [Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc c]
    exact Nat.le_trans (Nat.mul_le_mul_left (b^j) hi)
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left c ht)

theorem shift_five (hr : IsPrime r) (hl : 5≤r) (hk : 0<k) (hrk : k<r)
    (hb : 0<b) (hc : (k+1)*c^5≤2*(k*b^5))
    (hs : 2*a (r*r-4)*a r<a (r*r)*a (r+2)) :
    ∃ i, (r<i ∧ i≤r+2 ∨ r*r-4<i ∧ i<r*r) ∧ c*a (i-1)<b*a i := by
  have h₀ := Nat.mul_le_mul_right r hl
  apply Classical.byContradiction
  intro h
  have h₁ := shift_chain b c r 2 (fun i hl hu=>Nat.le_of_not_lt
    (fun hi=>h ⟨i,.inl ⟨hl,hu⟩,hi⟩))
  have h₂ := shift_chain b c (r*r-4) 3 (fun i hl hu=>Nat.le_of_not_lt
    (fun hi=>h ⟨i,.inr ⟨hl,by omega⟩,hi⟩))
  rw [show r*r-4+3=r*r-1 by omega] at h₂
  have h₃ := Nat.mul_le_mul_left (b^3) (square_control hr hl hk hrk)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (b^3)] at h₃
  have h₄ := Nat.mul_le_mul (Nat.le_trans h₃ (Nat.mul_le_mul_left _ h₂)) h₁
  rw [←Nat.mul_assoc k,←Nat.mul_assoc (k+1),Nat.mul_mul_mul_comm (k*b^3),
      Nat.mul_mul_mul_comm ((k+1)*c^3),Nat.mul_assoc k,Nat.mul_assoc (k+1),
      ←Nat.pow_add,←Nat.pow_add] at h₄
  have h₅ := Nat.le_trans h₄ (Nat.mul_le_mul_right _ hc)
  rw [Nat.mul_comm 2,Nat.mul_assoc (k*b^5),←Nat.mul_assoc 2] at h₅
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hs
    (Nat.mul_pos hk (Nat.pow_pos hb))) h₅

end A211384Rounding
#print axioms A211384Rounding.shift_chain
#print axioms A211384Rounding.shift_five
