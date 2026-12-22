import A211384Track22OrbitEvenScale

/-!
# A comparison without any restriction on width or unit steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_even_balance (h : Prior (p*p)) (hj : 1<j)
    (he : p=2*j+1) (hv : 2∣j) :
    Q 2 (p-1)*(Q p j+1) ≤ Q 2 j*Q (p+1) (p-1) := by
  have hn : (p+1)*(p-1)=p*p-1 := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.succ_mul]
    omega
  have h₀ : (j+1)*(p-1)=(p+1)*j := by
    rw [show p-1=2*j by omega,Nat.mul_left_comm,←Nat.mul_assoc,show 2*(j+1)=p+1 by omega]
  have hi := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ := h.row (by decide : 0<2) (by omega : 0<j+1) (by omega : 1<p-1) (.inr (by omega))
    (by rw [h₀,Nat.mul_left_comm,show 2*j=p-1 by omega,hn];omega)
  rw [h₀] at h₁
  have h₂ := lt_index (by omega : 1<p) (by omega : 0<j)
  have h₃ := gap (show p*j ≤ (p+1)*j by rw [Nat.succ_mul];omega)
  rw [←quot p j,←quot (p+1) j,Nat.succ_mul] at h₃
  have h₄ : Q p j < Q (p+1) j := by
    apply Nat.lt_of_not_ge
    intro hh
    have := Nat.mul_le_mul_right (a j) hh
    omega
  have h₅ := Nat.mul_le_mul h₁ h₄
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<j))
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₅)
  rw [Nat.mul_assoc,quot,quot,Nat.mul_left_comm 2 (p+1),show 2*j=p-1 by omega,
    Nat.mul_right_comm (Q 2 j),quot,show 2*j=p-1 by omega,Nat.mul_comm (a (p-1)),quot]
  exact Nat.le_refl _

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_even_balance
