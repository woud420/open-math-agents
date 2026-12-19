import A211384Track22FourBoundMixedTransfer

/-!
# Splitting each last deletion into two cubic shifts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_mixed_nine (hz : 10000≤z) (ht : 26*z+100≤t) :
    ∃ d i j, 0<i ∧ 0<j ∧ 13*z≤9*d ∧ d≤2*z ∧
      601*t≤1000*(i*d) ∧ 3*(i*d)≤2*t ∧ 547*t≤1000*(j*(3*d)) ∧ 3*(j*(3*d))≤2*t := by
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<4800*z) (by omega : 0<547*t)
  rw [Nat.mul_left_comm j 4800] at h₁ h₂
  obtain ⟨u,_,h₃,h₄⟩ := ceil_mul (by omega : 0<3000*j) (by omega : 0<547*t)
  rw [Nat.mul_comm u,Nat.mul_assoc] at h₃ h₄
  have hi' := Nat.mul_le_mul_left j hz
  rw [Nat.mul_comm j 10000] at hi'
  have hu : 100*u≤161*z := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left j (Nat.le_of_lt he)
    rw [Nat.mul_left_comm j 161,Nat.mul_left_comm j 100] at this
    omega
  let d := max u ((13*z+8)/9)
  have hd : 13*z≤9*d ∧ 100*d≤161*z := by unfold d;omega
  have h₅ : 9*(j*d)≤2*t := by
    by_cases he : (13*z+8)/9≤u
    · rw [show d=u by unfold d;exact Nat.max_eq_left he]
      omega
    have h₆ : 9*d≤13*z+8 := by unfold d;omega
    have h₇ := Nat.mul_le_mul_left j h₆
    rw [Nat.mul_add,Nat.mul_left_comm j 13,Nat.mul_comm j 8,Nat.mul_left_comm j 9] at h₇
    by_cases hl : j≤4
    · have := Nat.mul_le_mul_right z hl
      omega
    have := Nat.mul_le_mul_right z (by omega : 5≤j)
    omega
  obtain ⟨i,hi,h₈,h₉⟩ := ceil_mul (by omega : 0<1000*d) (by omega : 0<601*t)
  rw [Nat.mul_left_comm i 1000] at h₈ h₉
  have := Nat.mul_le_mul_left j (show u≤d from Nat.le_max_left ..)
  refine ⟨d,i,j,hi,hj,hd.1,by omega,h₈,by omega,?_,?_⟩
  · rw [Nat.mul_left_comm j 3];omega
  rw [Nat.mul_left_comm j 3];omega

end A211384Rounding
#print axioms A211384Rounding.fb_mixed_nine
