import A211384Track22OffsetLSevenPack

/-!
# Placing the ninefold quotient before the upper low interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_seven_fit (hp : 61≤p) (hq : p≤67) (hy : 10000≤y) (hz : 2*y+100≤z) :
    ∃ i d, 0< i ∧ 1<d ∧ d≤10*y ∧ p*y≤9*d ∧ 5*(p*z)+100≤24*(i*d) ∧ 9*(i*d)≤2*(p*z) := by
  have hpy := Nat.mul_le_mul_right y hp
  have hqy := Nat.mul_le_mul_right y hq
  have hpz := Nat.mul_le_mul_right z hp
  have hqz := Nat.mul_le_mul_right z hq
  obtain ⟨i,hi,hl,hu⟩ := ceil_mul (by omega : 0<240*y) (by omega : 0<5*(p*z)+100)
  rw [Nat.mul_left_comm i] at hl hu
  obtain ⟨d,hd,ha,hb⟩ := ceil_mul hi (by omega : 0<(5*(p*z)+123)/24)
  rw [Nat.mul_comm d] at ha hb
  have hc := Nat.mul_le_mul_left i hy
  rw [Nat.mul_comm i 10000] at hc
  have hv : d≤10*y := by
    apply Nat.le_of_not_gt
    intro hh
    have hh' := Nat.mul_le_mul_left i (show 10*y+1≤d from hh)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm i 10] at hh'
    omega
  by_cases he : p*y≤9*d
  · exact ⟨i,d,hi,by omega,hv,he,by omega,by omega⟩
  let e := (p*y+8)/9
  have hh : p*y≤9*e ∧ 9*e≤p*y+8 := by unfold e;omega
  have hh' := Nat.mul_le_mul_left i hh.2
  rw [Nat.mul_add,Nat.mul_comm i 8,Nat.mul_left_comm i 9,Nat.mul_left_comm i p] at hh'
  have hl' := Nat.mul_le_mul_left p (show 1000*(i*y)≤1995*z from by omega)
  rw [Nat.mul_left_comm p 1000,Nat.mul_left_comm p 1995] at hl'
  have := Nat.mul_le_mul_left i (by omega : d≤e)
  exact ⟨i,e,hi,by omega,by omega,hh.1,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.off_seven_fit
