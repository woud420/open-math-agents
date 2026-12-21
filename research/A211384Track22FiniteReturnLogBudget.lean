import A211384Track22FiniteReturnLogBreak

/-!
# Arithmetic for the binary fourth power cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_ladder_budget (hl : 12≤ i) (hm : i*m+2≤t+12*k)
    (hk : i*m≤7*i+12*k+23) : 4*2^(m+8*k)*3^(i*m+t+5*k) ≤ 2^(3*(i+t+12*k-2)) := by
  have h₁ := Nat.mul_le_mul_right m hl
  have h₂ : 41*(2+(m+8*k))+65*(i*m+t+5*k)≤41*(3*(i+t+12*k-2)) := by omega
  have h₃ := Nat.pow_le_pow_left (by decide : 3^41≤2^65) (i*m+t+5*k)
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₃
  apply Nat.le_of_not_lt
  intro hr
  apply Nat.not_le_of_lt (Nat.pow_lt_pow_left hr (by decide : 41≠0))
  rw [show 4=2^2 by decide,←Nat.pow_add,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
    Nat.mul_comm (2+(m+8*k)),Nat.mul_comm (i*m+t+5*k),Nat.mul_comm (3*_) 41]
  refine Nat.le_trans (Nat.mul_le_mul_left _ h₃) ?_
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h₂

theorem return_ladder_split (hl : 12≤ i) (hm : i*m≤j) :
    ∃ k t, t+12*k=j+2 ∧ i*m≤7*i+12*k+23 ∧
      (k=0 ∨ ∃ v, 7+v=m ∧ 12*k+12≤ i*v) := by
  let k := (i*m-7*i-12)/12
  have hx : i*m≤7*i+12*k+23 := by unfold k;omega
  have hy : 12*k≤ i*m := by unfold k;omega
  refine ⟨k,j+2-12*k,by omega,hx,?_⟩
  by_cases hr : k=0
  · exact .inl hr
  have hk : 7*i+12*k+12≤ i*m := by unfold k at *;omega
  have hu : 7≤m := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_comm i 7];omega : i*7≤ i*m) (by omega)
  exact .inr ⟨m-7,by omega,by rw [Nat.mul_sub,Nat.mul_comm i 7];omega⟩

end A211384Rounding
#print axioms A211384Rounding.return_ladder_budget
#print axioms A211384Rounding.return_ladder_split
