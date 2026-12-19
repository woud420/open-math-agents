import A211384Track22InterpShiftFive

/-!
# A small greedy multiplier at one of five earlier composite indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem shift_small (hi : b+2≤i) (hh : (b+1)*a (i-1)<b*a i) (hb : 0<b) :
    ¬IsPrime i ∧ multiplier i≤b := by
  rw [Nat.add_mul,Nat.one_mul] at hh
  constructor
  · intro he
    rw [prime_step he (by omega),Nat.mul_add,Nat.mul_one] at hh
    have := above (by omega : 1<i-1)
    omega
  apply Nat.le_of_not_lt
  intro he
  have hu := Nat.mul_le_mul_right (modulus i) (show b+1≤multiplier i from he)
  rw [multiplier_eq (by omega),Nat.add_mul,Nat.one_mul] at hu
  have h₀ := step_le (by omega : 3≤i)
  have hv := Nat.mul_le_mul_left b h₀
  rw [Nat.mul_add] at hv
  omega

theorem Prior.shift_witness (h : Prior n) (hr : IsPrime r) (hl : 11≤r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    ∃ i, (r<i ∧ i≤r+2 ∨ r*r-4<i ∧ i<r*r) ∧
      9*a (i-1)<8*a i ∧ ¬IsPrime i ∧ multiplier i≤8 := by
  have h₀ := Nat.mul_le_mul_right r hl
  obtain ⟨i,hi,hj⟩ := shift_five hr (by omega) (by decide : 0<10) hl (by decide : 0<8)
    (by decide : (10+1)*9^5≤2*(10*8^5)) (h.binary_square hr (by omega) hn hh).2
  exact ⟨i,hi,hj,shift_small (by omega : 8+2≤i) hj (by decide)⟩

theorem Prior.shift_seven (h : Prior n) (hr : IsPrime r) (hl : 41≤r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    ∃ i, (r<i ∧ i≤r+2 ∨ r*r-4<i ∧ i<r*r) ∧
      8*a (i-1)<7*a i ∧ ¬IsPrime i ∧ multiplier i≤7 := by
  have h₀ := Nat.mul_le_mul_right r hl
  obtain ⟨i,hi,hj⟩ := shift_five hr (by omega) (by decide : 0<40) hl (by decide : 0<7)
    (by decide : (40+1)*8^5≤2*(40*7^5)) (h.binary_square hr (by omega) hn hh).2
  exact ⟨i,hi,hj,shift_small (by omega : 7+2≤i) hj (by decide)⟩

end A211384Rounding
#print axioms A211384Rounding.shift_small
#print axioms A211384Rounding.Prior.shift_witness
#print axioms A211384Rounding.Prior.shift_seven
