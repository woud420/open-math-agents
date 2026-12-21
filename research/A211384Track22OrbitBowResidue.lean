import A211384Track22OrbitBowUnit

/-!
# The least positive solution left after removing complete products
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_minimal {X P L U : Nat} (hx : 1 < X) (hy : X < P)
    (hs : L*X=U*P+1) :
    ∃ z m, 0 < m ∧ m < X ∧ 0 < z ∧ z < P ∧ z*X=m*P+1 ∧
      U=U/X*X+m ∧ L=U/X*P+z ∧ U/X=L/P := by
  let c := U/X
  let m := U%X
  have he : U=c*X+m := by
    unfold c m
    rw [Nat.add_comm,Nat.mul_comm,Nat.mod_add_div]
  have hm : m < X := Nat.mod_lt _ (by omega)
  have h₁ := hs
  rw [he,Nat.add_mul,Nat.mul_right_comm c] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right (by omega : c*P*X < L*X)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h₂)
  rw [hz,Nat.add_mul] at h₁
  have h₃ : z*X=m*P+1 := by omega
  have h₄ := Nat.le_mul_of_pos_left X (by omega : 0 < z)
  have h₅ : 0 < m := by
    by_cases hv : m=0
    · rw [hv,Nat.zero_mul] at h₃
      omega
    omega
  have h₆ := Nat.mul_le_mul_right P hm
  rw [Nat.succ_mul,Nat.mul_comm X P] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_right (by omega : z*X < P*X)
  refine ⟨z,m,h₅,hm,by omega,h₇,h₃,he,hz,?_⟩
  change c=L/P
  rw [hz,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt h₇,Nat.zero_add]

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_minimal
