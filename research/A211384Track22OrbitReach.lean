import A211384Track22InterpPackReach

/-!
# Covering one doubling when the multiplier is small
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_reach_next (hz : 2*m≤z) (hq : 2*m≤q)
    (hm : 2≤m) (hy : m*y≤q*z) :
    ∃ d i, 2≤d ∧ ¬2∣d ∧ d-1=2*(m-1) ∧
      q*(z-1)≤d*i ∧ d*i<q*z ∧ y≤2*i := by
  have hp : 0<q*(z-1) := Nat.mul_pos (by omega) (by omega)
  have hv := Nat.le_mul_of_pos_right q (by omega : 0<z)
  obtain ⟨i,_,ha,hb⟩ := ceil_mul (by omega : 0<2*m-1) hp
  refine ⟨2*m-1,i,by omega,by omega,by omega,by rwa [Nat.mul_comm _ i],?_,?_⟩
  · rw [Nat.mul_comm]
    rw [Nat.mul_sub q,Nat.mul_one] at hb
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
  have hd := Nat.mul_le_mul_right (2*m-1) hy
  have he := Nat.mul_le_mul_right (2*m) ha
  have hf : (q*z)*(2*m-1)≤q*(z-1)*(2*m) := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*m-1)
  exact Nat.le_trans (Nat.le_trans hd hf) (Nat.le_trans he (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.orbit_reach_next
