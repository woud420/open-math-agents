import A211384Track22TriBand

/-!
# Odd multiples on both sides of a third low index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def TriWindow (t x : Nat) := ∃ k m u v, ¬2∣k ∧ ¬2∣m ∧ 0<k ∧ 0<m ∧
    51*t≤100*u ∧ 100*u≤65*t ∧ 51*t≤100*v ∧ 100*v≤65*t ∧
    k*u≤x ∧ x≤m*v ∧ 2*(m*v)≤3*(k*u)

theorem tri_window (ht : 10000≤t) (hx : 2*t≤x) : TriWindow t x := by
  by_cases hn : 10*x≤28*t
  · let u := (64*t+99)/100
    let v := (565*t+999)/1000
    have hu : 64*t≤100*u ∧ 100*u≤64*t+99 := by unfold u;omega
    have hv : 565*t≤1000*v ∧ 1000*v≤565*t+999 := by unfold v;omega
    exact ⟨3,5,u,v,by decide,by decide,by decide,by decide,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by omega : 0<100*t) (by omega : 0<124*x)
  obtain ⟨m,hm,ho',h₃,h₄⟩ := odd_above (by omega : 0<100*t) (by omega : 0<155*x)
  rw [Nat.mul_left_comm k 100] at h₁ h₂
  rw [Nat.mul_left_comm m 100] at h₃ h₄
  obtain ⟨u,_,hu,hu'⟩ := ceil_mul (by omega : 0<100*k)
    (by omega : 0<max (51*(k*t)) (80*x))
  obtain ⟨v,_,hv,hv'⟩ := ceil_mul (by omega : 0<100*m)
    (by omega : 0<max (51*(m*t)) (100*x))
  rw [Nat.mul_comm u,Nat.mul_assoc] at hu hu'
  rw [Nat.mul_comm v,Nat.mul_assoc] at hv hv'
  have hi := Nat.mul_le_mul_left k ht
  have hj := Nat.mul_le_mul_left m ht
  rw [Nat.mul_comm k 10000] at hi
  rw [Nat.mul_comm m 10000] at hj
  refine ⟨k,m,u,v,ho,ho',hk,hm,?_,?_,?_,?_,by omega,by omega,by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_left_comm k 51,Nat.mul_left_comm k 100]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_left_comm k 65,Nat.mul_left_comm k 100]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.mul_left_comm m 51,Nat.mul_left_comm m 100]
    omega
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 65,Nat.mul_left_comm m 100]
  omega

end A211384Rounding
#print axioms A211384Rounding.tri_window
