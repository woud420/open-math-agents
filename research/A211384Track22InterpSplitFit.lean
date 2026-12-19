import A211384Track22InterpSplitLow

/-!
# Choosing the two splitting factors at a growing least prime
-/
namespace A211384Rounding

variable {q r s k m x : Nat}

theorem interp_split_fit (hq : 3≤q) (hr : 19≤r) (hs : r<s) (hl : q≤s) :
    ∃ k m, 0<k ∧ 0<m ∧ ¬2∣m ∧ r≤4*k ∧ r≤3*m ∧
      3*(k*s+q)≤r*s ∧ 4*(m*((s+2)*q)+2*k)≤2*q*(r*s) := by
  let k := (r+3)/4
  let m := 2*((r+2)/6)+1
  have hk : r≤4*k ∧ 4*k≤r+3 := by unfold k;omega
  have hm : r≤3*m ∧ 3*m≤r+5 := by unfold m;omega
  refine ⟨k,m,by omega,by omega,by unfold m;omega,hk.1,hm.1,?_,?_⟩
  · have := Nat.mul_le_mul_right s (by omega : 3*k+3≤r)
    rw [Nat.add_mul,Nat.mul_assoc] at this
    omega
  have h₁ : 4*(m*(s+2))+4*k≤2*(r*s) := by
    have h₂ := Nat.mul_le_mul_right s (by omega : 4*m+5≤2*r)
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at h₂
    rw [Nat.mul_add,Nat.mul_comm m 2]
    omega
  have h₃ := Nat.mul_le_mul_right q h₁
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc 4 k,
    Nat.mul_right_comm 2 (r*s) q] at h₃
  have h₄ := Nat.mul_le_mul_left k hq
  rw [Nat.mul_comm k 3] at h₄
  rw [Nat.mul_add]
  omega

theorem interp_split_factor (hx : 0<x) (hk : 0<k) (hl : r≤m*k) :
    Q r x≤Q m (k*x)*Q k x := by
  rw [←q_mul hk hx]
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot,quot]
  exact term_mono (Nat.mul_le_mul_right _ hl)

end A211384Rounding
#print axioms A211384Rounding.interp_split_fit
#print axioms A211384Rounding.interp_split_factor
