import A211384Track22OffsetLNineStep

/-!
# Placement on either side of the upper doubling interval at thirty one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_thirty_lower (hy : 10000≤y) (hz : 2*y+100≤z) :
    ∃ i d, 0< i ∧ 1<d ∧ d≤6*y ∧ 31*y≤7*d ∧ 88*z≤10*(i*d) ∧ 7*(i*d)≤62*z := by
  obtain ⟨i,hi,hl,hu⟩ := ceil_mul (by omega : 0<60*y) (by omega : 0<88*z)
  rw [Nat.mul_left_comm i] at hl hu
  obtain ⟨d,hd,ha,hb⟩ := ceil_mul hi (by omega : 0<(88*z+9)/10)
  rw [Nat.mul_comm d] at ha hb
  have hc := Nat.mul_le_mul_left i hy
  rw [Nat.mul_comm i 10000] at hc
  have hv : d≤6*y := by
    apply Nat.le_of_not_gt
    intro hh
    have hh' := Nat.mul_le_mul_left i (show 6*y+1≤d from hh)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm i 6] at hh'
    omega
  by_cases he : 31*y≤7*d
  · exact ⟨i,d,hi,by omega,hv,he,by omega,by omega⟩
  let e := (31*y+6)/7
  have hh : 31*y≤7*e ∧ 7*e≤31*y+6 := by unfold e;omega
  have hh' := Nat.mul_le_mul_left i hh.2
  rw [Nat.mul_add,Nat.mul_comm i 6,Nat.mul_left_comm i 7,Nat.mul_left_comm i 31] at hh'
  have := Nat.mul_le_mul_left i (by omega : d≤e)
  exact ⟨i,e,hi,by omega,by omega,hh.1,by omega,by omega⟩

theorem off_thirty_upper (hy : 10000≤y) (hz : 2*y+100≤z) :
    ∃ j u, 0<j ∧ ¬2∣j ∧ 1<u ∧ u≤20*y ∧ 31*y≤2*u ∧ 31*z≤j*u ∧ 10*(j*u)≤396*z := by
  obtain ⟨j,hj,ho,hl,hu⟩ := odd_above (by omega : 0<20*y) (by omega : 0<31*z)
  rw [Nat.mul_left_comm j] at hl hu
  obtain ⟨d,hd,ha,hb⟩ := ceil_mul hj (by omega : 0<31*z)
  rw [Nat.mul_comm d] at ha hb
  have hc := Nat.mul_le_mul_left j hy
  rw [Nat.mul_comm j 10000] at hc
  have hv : d≤20*y := by
    apply Nat.le_of_not_gt
    intro hh
    have hh' := Nat.mul_le_mul_left j (show 20*y+1≤d from hh)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm j 20] at hh'
    omega
  by_cases he : 31*y≤2*d
  · exact ⟨j,d,hj,ho,by omega,hv,he,ha,by omega⟩
  let e := (31*y+1)/2
  have hh : 31*y≤2*e ∧ 2*e≤31*y+1 := by unfold e;omega
  have hh' := Nat.mul_le_mul_left j hh.2
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm j 2,Nat.mul_left_comm j 31] at hh'
  have := Nat.mul_le_mul_left j (by omega : d≤e)
  exact ⟨j,e,hj,ho,by omega,by omega,hh.1,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.off_thirty_lower
#print axioms A211384Rounding.off_thirty_upper
