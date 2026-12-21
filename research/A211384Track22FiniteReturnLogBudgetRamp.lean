import A211384Track22FiniteReturnLogRungBound

/-!
# Converting the prime gap estimate to a bound on the greedy quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnRamp.budget (h : ReturnRamp i u m j)
    (hu : u=5 ∨ u=6) (hw : t+12*k+i=j+1) (hk : k=(i*m-7*i-8)/12) :
    4*2^(m+8*k)*3^(i*m+t+u*k) ≤ 2^(3*j) := by
  have h₂ : 41*(2+(m+8*k))+65*(i*m+t+u*k)≤41*(3*j) := by
    unfold ReturnRamp returnGain at h
    rw [←hk] at h
    rcases hu with rfl|rfl <;> omega
  have h₃ := Nat.pow_le_pow_left (by decide : 3^41≤2^65) (i*m+t+u*k)
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₃
  apply Nat.le_of_not_lt
  intro hr
  apply Nat.not_le_of_lt (Nat.pow_lt_pow_left hr (by decide : 41≠0))
  rw [show 4=2^2 by decide,←Nat.pow_add,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
    Nat.mul_comm (2+(m+8*k)),Nat.mul_comm (i*m+t+u*k),Nat.mul_comm (3*_) 41]
  refine Nat.le_trans (Nat.mul_le_mul_left _ h₃) ?_
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h₂

theorem return_rung_split (hl : 6≤ i) (hm : i*m+i≤j) :
    ∃ k t, t+12*k+i=j+1 ∧ k=(i*m-7*i-8)/12 ∧
      (k=0 ∨ ∃ v, 7+v=m ∧ 12*k+8≤ i*v) := by
  let k := (i*m-7*i-8)/12
  have hy : 12*k≤ i*m := by unfold k;omega
  refine ⟨k,j+1-12*k-i,by omega,rfl,?_⟩
  by_cases hr : k=0
  · exact .inl hr
  have hk : 7*i+12*k+8≤ i*m := by unfold k at *;omega
  have hu : 7≤m := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_comm i 7];omega : i*7≤ i*m) (by omega)
  exact .inr ⟨m-7,by omega,by rw [Nat.mul_sub,Nat.mul_comm i 7];omega⟩

end A211384Rounding
#print axioms A211384Rounding.ReturnRamp.budget
#print axioms A211384Rounding.return_rung_split
