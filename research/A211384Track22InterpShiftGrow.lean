import A211384Track22InterpShiftGeom

/-!
# A linear bound for the greedy multiplier on any interval of fast growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem shift_budget (b j : Nat) :
    j*(b+1)^j+(b+1)*b^j≥(b+1)*(b+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Nat.mul_le_mul_left b ih
    rw [Nat.mul_add,Nat.mul_left_comm b (b+1) (b^j)] at hh
    rw [Nat.pow_succ' (m:=b+1),Nat.pow_succ' (m:=b),Nat.succ_mul,Nat.mul_left_comm j (b+1)]
    rw [Nat.add_mul (b) 1 (j*_),Nat.one_mul,Nat.add_mul (b) 1 ((b+1)*_),Nat.one_mul]
    omega

theorem shift_cost (hj : 0<j) : 3*(4*j+1)^j≤4*(4*j)^j := by
  have he := shift_budget (4*j) j
  have hv : (4*j)^j≤(4*j+1)^j := Nat.pow_le_pow_left (Nat.le_succ (4*j)) j
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul] at he
  apply Nat.le_of_mul_le_mul_left _ hj
  rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm j 3,Nat.mul_comm j 4,
    Nat.mul_assoc 3,Nat.mul_assoc 4]
  rw [Nat.mul_assoc 4,Nat.mul_assoc 4] at he
  omega

theorem shift_moderate (hj : 0<j) (hx : 4*j+1≤x)
    (hh : ¬∃ i, x<i ∧ i≤x+j ∧ ¬IsPrime i ∧ multiplier i≤4*j ∧
      (4*j+1)*a (i-1)<(4*j)*a i) :
    3*a (x+j)≤4*a x := by
  have hi : (4*j)^j*a (x+j)≤(4*j+1)^j*a x := by
    apply Nat.le_of_not_lt
    intro he
    obtain ⟨i,ha,hb,hc,hd,hf⟩ := shift_one (by omega) (by omega : 0<4*j) he
    exact hh ⟨i,ha,hb,hd,hf,hc⟩
  have ht := Nat.mul_le_mul_left 3 hi
  rw [←Nat.mul_assoc 3,←Nat.mul_assoc 3] at ht
  have hv := Nat.le_trans ht (Nat.mul_le_mul_right _ (shift_cost hj))
  rw [Nat.mul_comm 3,Nat.mul_comm 4 ((4*j)^j),Nat.mul_assoc,Nat.mul_assoc ((4*j)^j)] at hv
  exact Nat.le_of_mul_le_mul_left hv (Nat.pow_pos (by omega))

end A211384Rounding
#print axioms A211384Rounding.shift_budget
#print axioms A211384Rounding.shift_cost
#print axioms A211384Rounding.shift_moderate
