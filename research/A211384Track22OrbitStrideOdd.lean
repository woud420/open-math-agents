import A211384Track22OrbitStrideTop

/-!
# Rounding to an odd length even when the smaller side exceeds the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_stride_odd (hi : 2≤ i) (hp : 6*i≤p+2)
    (hw : 6*i≤w) (ho : ¬2∣p) :
    ∃ s, ¬2∣s ∧ p*(w+1)≤s*w ∧ ∀ c, c<2*i → s*c≤(p-1)*(c+1) := by
  by_cases hl : p≤2*w
  · refine ⟨p+2,by omega,by rw [Nat.mul_succ,Nat.add_mul];omega,?_⟩
    intro c hc
    rw [show p+2=p-1+3 by omega,Nat.add_mul,Nat.mul_succ]
    omega
  obtain ⟨s,_,hs,ha,hb⟩ := odd_above (by omega : 0<w)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<w+1))
  refine ⟨s,hs,ha,?_⟩
  intro c hc
  have h₁ : 3*c≤w := by omega
  have h₂ := Nat.mul_le_mul_right c (show p+3*w≤3*(p-1) by omega)
  have h₃ := Nat.mul_le_mul_left (p-1) h₁
  have h₄ := Nat.mul_le_mul_right c (Nat.le_of_lt hb)
  apply Nat.le_of_mul_le_mul_right _ (show 0<w by omega)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans h₄
  have h₅ : (p+3*w)*c≤(p-1)*w :=
    Nat.le_trans h₂ (by rw [Nat.mul_comm 3, Nat.mul_assoc];exact h₃)
  have hv := Nat.le_mul_of_pos_left w (by omega : 0<p)
  rw [show p*(w+1)+2*w=(p-1)*w+(p+3*w) by rw [Nat.mul_succ,Nat.sub_mul,Nat.one_mul];omega,
    Nat.add_mul,Nat.mul_succ (p-1) c,Nat.add_mul _ (p-1) w,Nat.mul_right_comm (p-1) w]
  exact Nat.add_le_add_left h₅ _

end A211384Rounding
#print axioms A211384Rounding.orbit_stride_odd
