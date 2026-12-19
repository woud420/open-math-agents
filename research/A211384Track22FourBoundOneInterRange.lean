import A211384Track22FourBoundOneOmniBound

/-!
# Choosing a smaller denominator for an asymmetric pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem inter_range (hi : 0<i) (hz : 10000*i≤z) (hv : 2*(z+i+2)≤v) :
    ∃ j d, 0<j ∧ 1<d ∧ 100*d≤82*z ∧ 2*(z+i)≤3*d ∧ max (5*((v+1)/2)) (2*(v+z+2))≤5*(j*d) ∧ 3*(j*d)≤2*v := by
  let w := 82*z/100
  let M := max (5*((v+1)/2)) (2*(v+z+2))
  have hM : 5*((v+1)/2)≤M ∧ 2*(v+z+2)≤M ∧ (M=5*((v+1)/2) ∨ M=2*(v+z+2)) := by
    unfold M;omega
  have hw : 100*w≤82*z ∧ 82*z≤100*w+99 := by unfold w;omega
  obtain ⟨j,hj,hl,hh⟩ := ceil_mul (by omega : 0<5*w) (by omega : 0<M)
  rw [Nat.mul_left_comm j 5] at hl hh
  have h₀ := Nat.mul_le_mul_left j (by omega : 8000*i≤w)
  rw [Nat.mul_left_comm j] at h₀
  have h₁ := Nat.le_mul_of_pos_right j hi
  have h₂ : j*(z+i+2)≤v := by
    by_cases he : j≤2
    · have := Nat.mul_le_mul_right (z+i+2) he
      omega
    have hj' := Nat.mul_le_mul_right z (by omega : 3≤j)
    have hz' := Nat.mul_le_mul_left j (by omega : 409*z≤500*w)
    rw [Nat.mul_left_comm j,Nat.mul_left_comm j 500] at hz'
    have hm := Nat.mul_le_mul_left j (by omega : 1000*(i+2)≤z)
    rw [Nat.mul_left_comm j] at hm
    rw [show z+i+2=z+(i+2) by omega,Nat.mul_add]
    omega
  have h₃ := h₂
  rw [Nat.mul_add,Nat.mul_comm j 2] at h₃
  obtain ⟨d,hd,h₄,h₅⟩ := ceil_mul (by omega : 0<5*j)
    (by omega : 0<max (M) (5*j*((2*(z+i)+2)/3)))
  rw [Nat.mul_comm d] at h₄ h₅
  have h₆ : d≤w := by
    apply Nat.le_of_not_gt
    intro he
    have h₇ := Nat.mul_le_mul_left (5*j) (by omega : w+1≤d)
    have h₈ := Nat.mul_le_mul_left (5*j) (by omega : (2*(z+i)+2)/3≤w)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at h₇
    rw [Nat.mul_assoc 5 j w] at h₈
    rw [Nat.mul_assoc 5 j d] at h₅
    rw [Nat.mul_assoc 5 j d] at h₇
    omega
  have h₇ := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_max_right _ _) h₄) (by omega : 0<5*j)
  have h₈ : 3*(j*d)≤2*v := by
    by_cases he : d≤(2*(z+i)+2)/3
    · have := Nat.mul_le_mul_left j (by omega : 3*d≤2*(z+i+2))
      rw [Nat.mul_left_comm j,Nat.mul_left_comm j 2] at this
      omega
    have h₉ := Nat.mul_le_mul_left (5*j) (by omega : (2*(z+i)+2)/3+1≤d)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc] at h₉
    rw [Nat.mul_assoc,Nat.mul_assoc] at h₅
    have : 100*j≤v := by
      have := Nat.mul_le_mul_left j (by omega : 100≤z+i+2)
      rw [Nat.mul_comm j 100] at this
      omega
    omega
  rw [Nat.mul_assoc] at h₄
  rw [Nat.mul_assoc] at h₄
  exact ⟨j,d,hj,by omega,by omega,by omega,by omega,h₈⟩

end A211384Rounding
#print axioms A211384Rounding.inter_range
